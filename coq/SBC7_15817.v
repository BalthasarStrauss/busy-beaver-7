(* SBC7_15817.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15817) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15817_00 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_0LF0LA_0RE1RB_0LC---_0LG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RE_0RF0RA_0LE1LB_0RC---_0RG1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15817_01 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_0LF0LA_0RE1RB_0LC---_0RC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RE_0RF0RA_0LE1LB_0RC---_0LC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15817_02 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_0LF0LA_0RE1RB_0LC---_0RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RE_0RF0RA_0LE1LB_0RC---_0LG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15817_03 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_0LF0LA_0RE1RB_0LC---_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RE_0RF0RA_0LE1LB_0RC---_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15817_04 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_0LF0LA_0RE1RB_1LA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RE_0RF0RA_0LE1LB_1RA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15817_05 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_0LF0LA_0RG1RB_0LC---_0RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RE_0RF0RA_0LG1LB_0RC---_0LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15817_06 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_0LF0LA_1LA1RB_1LA0LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RE_0RF0RA_1RA1LB_1RA0RG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15817_07 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_0LF0LA_1RG1RB_0LC---_0RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RE_0RF0RA_1LG1LB_0RC---_0LG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15817_08 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_1LE0LA_0LF1RB_1LA0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RE_1RE0RA_0RF1LB_1RA0LE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15817_09 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_1LF0LA_---1RB_1LA0LC_1LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RE_1RF0RA_---1LB_1RA0RC_1RG0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15817_10 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_1LF0LA_---1RB_1LA1LG_0RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RE_1RF0RA_---1LB_1RA1RG_0LB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15817_11 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_1LF0LA_0RC1RB_0LC---_0RB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RE_1RF0RA_0LC1LB_0RC---_0LB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15817_12 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_1LF0LA_0RC1RB_0LC0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RE_1RF0RA_0LC1LB_0RC0LE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15817_13 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_1LF0LA_0RC1RB_1LC0RE_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RE_1RF0RA_0LC1LB_1RC0LE_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15817_14 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_1LF0LA_0RG1RB_0LC0RE_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RE_1RF0RA_0LG1LB_0RC0LE_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
