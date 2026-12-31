(* SBC7_19024.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19024) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1001 d1a=1001 *)
Lemma sbc7_19024_00 : ~halts (TM_from_str "1RB0RE_1LC0LE_0RG0LD_1LA1LA_1RC1LF_1LB1LB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_0LG0RD_1RA1RA_1LC1RF_1RB1RB_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B D [1] [1] [0;1] [1] [1;0;1;1] [1;0;0;1] [0;1;0;1] [1;0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1001 d1a=1001 *)
Lemma sbc7_19024_01 : ~halts (TM_from_str "1RB0RE_1LC0LE_0RG0LD_1LA1LA_1RC1LF_1RE1LB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_0LG0RD_1RA1RA_1LC1RF_1LE1RB_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A B D [1] [1] [0;1] [1] [1;0;1;1] [1;0;0;1] [0;1;0;1] [1;0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0011 d1a=001 *)
Lemma sbc7_19024_02 : ~halts (TM_from_str "1RB0RE_1LC0LE_0RG0LD_1LA1LG_1RC1LF_1LB---_0RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_0LG0RD_1RA1RG_1LC1RF_1RB---_0LC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A C [0] [1] [1;0] [1] [0;1;1;1] [0;0;1;1] [1;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19024_03 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LD1LC_0LE0LB_1LF0RG_0RE---_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_1RD1RC_0RE0RB_1RF0LG_0LE---_1LA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19024_04 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LD1LC_1RA0LB_0RG0RF_1RA0LD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_1RD1RC_1LA0RB_0LG0LF_1LA0RD_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_19024_05 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LD1LC_1RA0LB_0RG0RF_1RA0LF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_1RD1RC_1LA0RB_0LG0LF_1LA0RF_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19024_06 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LE1LD_0RA---_0LG1RF_0RC0LB_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_1RE1RD_0LA---_0RG1LF_0LC0RB_1LF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19024_07 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RE1LD_0LC1LE_0RF0LG_---1RG_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19024_08 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RE1LD_0LC1LE_0RF1RB_---1RG_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19024_09 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RE1LD_0LC1LE_0RF1RB_---1RG_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19024_10 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RE1LD_0LC1RG_0RF1RB_---1RG_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19024_11 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RF1LD_1LE1LG_0LC1RF_0RD0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RE_1LF1RD_1RE1RG_0RC1LF_0LD0RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_19024_12 : ~halts (TM_from_str "1RB0RE_1LC0LF_0LB1RD_---1LE_0RC1RA_1RG0LE_1RF1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_19024_13 : ~halts (TM_from_str "1RB0RE_1LC0LF_1LE1LD_1LB0LE_0RF0RF_1LG1RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RF_1RE1RD_1RB0RE_0LF0LF_1RG1LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19024_14 : ~halts (TM_from_str "1RB0RE_1LC0LF_1RA1LD_0LB0LG_1RF1LC_0RD0RE_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC0RF_1LA1RD_0RB0RG_1LF1RC_0LD0LE_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
