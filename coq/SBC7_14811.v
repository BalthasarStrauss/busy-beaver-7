(* SBC7_14811.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14811) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14811_00 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RB1LC_1LE1LB_1RF0RF_1RG1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14811_01 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RB1LC_1LE1LB_1RF0RF_1RG1RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14811_02 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RB1LC_1LE1LB_1RF0RF_1RG1RA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14811_03 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RB1LC_1LE1LB_1RF0RF_1RG1RA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14811_04 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RB1LC_1LE1LB_1RF0RG_0LB1RA_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14811_05 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RB1LC_1LE1LB_1RF0RG_1RA1RA_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14811_06 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RB1LC_1LE1LB_1RF0RG_1RC1RA_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_14811_07 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RE1LD_0LB1RG_0RF0RA_1LA---_1RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F F [0] [0] [0;1;0] [0] [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14811_08 : ~halts (TM_from_str "1RB0RE_0LC0RE_0LA0LD_1RC0LG_1RF1LC_1LD0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LE_0RA0RD_1LC0RG_1LF1RC_1RD0LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14811_09 : ~halts (TM_from_str "1RB0RE_0LC0RE_0LD0RC_0RE0LG_1RF1LB_1LD0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LE_0RD0LC_0LE0RG_1LF1RB_1RD0LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14811_10 : ~halts (TM_from_str "1RB0RE_0LC0RE_0RE0LD_1LA---_1RF1LG_1LC0RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LE_0LE0RD_1RA---_1LF1RG_1RC0LE_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14811_11 : ~halts (TM_from_str "1RB0RE_0LC0RE_0RE0LD_1LA---_1RF1LG_1LG0RE_0LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LE_0LE0RD_1RA---_1LF1RG_1RG0LE_0RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_14811_12 : ~halts (TM_from_str "1RB0RE_0LC0RE_0RE0LD_1LB1RG_1RF0RE_1RA1RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B E C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14811_13 : ~halts (TM_from_str "1RB0RE_0LC0RE_0RE0LD_1LE---_1RF0LB_1LC1RG_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LE_0LE0RD_1RE---_1LF0RB_1RC1LG_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14811_14 : ~halts (TM_from_str "1RB0RE_0LC0RE_0RF0LD_1LA---_1LC1LG_1LC1RE_0LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LE_0LF0RD_1RA---_1RC1RG_1RC1LE_0RB1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
