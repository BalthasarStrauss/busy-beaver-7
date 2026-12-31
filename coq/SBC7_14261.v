(* SBC7_14261.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14261) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14261_00 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RA0LD_1LA0RF_0LD1LC_0LC0LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LA0RD_1RA0LF_0RD1RC_0RC0RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14261_01 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RA0LD_1LA0RF_0LD1LC_0LC1LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LA0RD_1RA0LF_0RD1RC_0RC1RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14261_02 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RA0LD_1LA0RG_1RF---_1LA1RD_1RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F G [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14261_03 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RA0LD_1LA1LG_0LF1LC_0LC0RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LA0RD_1RA1RG_0RF1RC_0RC0LA_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14261_04 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RA0LD_1LA1LG_0LF1LC_0LC0RF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LA0RD_1RA1RG_0RF1RC_0RC0LF_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14261_05 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RA0LD_1LA1LG_0LF1LD_0LC0RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LA0RD_1RA1RG_0RF1RD_0RC0LF_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14261_06 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RA0LD_1LA1RC_0LC0LA_0LC0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LA0RD_1RA1LC_0RC0RA_0RC0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14261_07 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RA0LD_1RE1LC_0LF0RG_0LC1LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LA0RD_1LE1RC_0RF0LG_0RC1RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [0] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14261_08 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RC0LD_1LA---_0LF0RB_0LG0RA_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LC0RD_1RA---_0RF0LB_0RG0LA_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14261_09 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RC0LD_1LA---_0LF0RB_0LG0RF_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LC0RD_1RA---_0RF0LB_0RG0LF_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14261_10 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RC0LD_1LA---_0LF1LA_0LG0RA_1RE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LC0RD_1RA---_0RF1RA_0RG0LA_1LE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14261_11 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RC0LD_1LA---_0LF1LA_0LG0RF_0RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LE_0LC0RD_1RA---_0RF1RA_0RG0LF_0LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14261_12 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RC0LD_1LA---_0RA0RB_1LG0RE_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_14261_13 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RC0LD_1LA---_0RA0RG_1LG0RE_1LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [1] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_14261_14 : ~halts (TM_from_str "1RB0LF_1LC1RE_0RD1RC_1LE1RB_0LA---_0LG0LC_0RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [1;0;1] 15000%N. Qed.
