(* SBC7_20013.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20013) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20013_00 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RG0LD_1LE1LE_1LA0LF_0LC1LB_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LG0RD_1RE1RE_1RA0RF_0RC1RB_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20013_01 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RG0LD_1LE1LE_1LA0LF_0LC1LB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LG0RD_1RE1RE_1RA0RF_0RC1RB_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20013_02 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RG0LD_1LE1LE_1LA0LF_0LC1LB_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LG0RD_1RE1RE_1RA0RF_0RC1RB_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A E C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20013_03 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RG0LD_1LE1LE_1LA0LF_0LC1LB_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LA_1LG0RD_1RE1RE_1RA0RF_0RC1RB_---1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=1 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20013_04 : ~halts (TM_from_str "1RB1RA_1LC0RB_1LE0LD_1RA1LD_0LC0LF_1RG1LF_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LB_1RE0RD_1LA1RD_0RC0RF_1LG1RF_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 1%nat B E C [0] [1] [0] [1] [0;1] [1;1] [0;0] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20013_05 : ~halts (TM_from_str "1RB1RA_1LC0RC_---1LD_1LE1LG_1RF0LD_1LA0RE_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LC_---1RD_1RE1RG_1LF0RD_1RA0LE_1RF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_20013_06 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RA0RD_0LE1LD_0LB1LF_1RA0LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_20013_07 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RA0RD_0LE1LD_0LF1LG_1LC---_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20013_08 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RA1LD_0LE1LG_1LF0RD_0LC0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LC_0LA1RD_0RE1RG_1RF0LD_0RC0RD_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20013_09 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RA1LD_0LE1LG_1LF0RD_1RB0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LC_0LA1RD_0RE1RG_1RF0LD_1LB0RD_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20013_10 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RA1LD_0LE1LG_1LF1LA_0LC0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LC_0LA1RD_0RE1RG_1RF1RA_0RC0RD_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20013_11 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RA1LD_0LE1LG_1LF1LA_1RB0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LC_0LA1RD_0RE1RG_1RF1RA_1LB0RD_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20013_12 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RA1LD_0LE1LG_1LF1LF_0LC0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LC_0LA1RD_0RE1RG_1RF1RF_0RC0RD_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20013_13 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RA1LD_0LE1LG_1LF1LF_1RB0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LC_0LA1RD_0RE1RG_1RF1RF_1LB0RD_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20013_14 : ~halts (TM_from_str "1RB1RA_1LC0RC_0RA1RD_0LF1LE_1LG0LD_1LC0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.
