(* SBC7_15818.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15818) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15818_00 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_1LF0LA_1RG1RB_0LC---_0RG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RE_1RF0RA_1LG1LB_0RC---_0LG0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15818_01 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LF_0LC0LE_1LF1LD_0RF1RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RF_0RC0RE_1RF1RD_0LF1LB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15818_02 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LG_0LC0LE_0LF1LD_0RA---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RG_0RC0RE_0RF1RD_0LA---_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15818_03 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LG_0LC0LE_1LF1LD_0LC---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RG_0RC0RE_1RF1RD_0RC---_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15818_04 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LG_0LC0LE_1LF1LD_0RA---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RG_0RC0RE_1RF1RD_0LA---_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15818_05 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LG_0LC0LE_1LF1LD_0RE---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RG_0RC0RE_1RF1RD_0LE---_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15818_06 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LG_0LC0LE_1LF1LD_0RG---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RG_0RC0RE_1RF1RD_0LG---_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15818_07 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0RA_0RF1RE_0RB0LF_0LC0LD_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [1] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15818_08 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0RE_0RE1RC_0RF0LE_0LC0RB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15818_09 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0RE_0RE1RC_0RF0LE_0LC0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15818_10 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1LE_0LF0LA_0RB0RD_0LC---_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1RE_0RF0RA_0LB0LD_0RC---_1RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15818_11 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1LE_0LF0LA_0RB0RD_1LC---_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1RE_0RF0RA_0LB0LD_1RC---_0RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15818_12 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1LE_0LF0LA_0RB0RD_1LC---_1LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1RE_0RF0RA_0LB0LD_1RC---_1RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15818_13 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1LE_0LF0LA_0RB0RD_1LC---_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1RE_0RF0RA_0LB0LD_1RC---_1LA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15818_14 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1LE_0LF0LA_1LG0RD_0LC---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1RE_0RF0RA_1RG0LD_0RC---_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
