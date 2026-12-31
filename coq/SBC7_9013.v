(* SBC7_9013.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9013) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9013_00 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD0RG_0LA---_0LF0RA_1LC0LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD0LG_0RA---_0RF0LA_1RC0RG_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9013_01 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD0RG_0LA---_0LF0RD_1LC0LD_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD0LG_0RA---_0RF0LD_1RC0RD_1RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9013_02 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD0RG_0LA---_0LF1RB_1LC0LD_1LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD0LG_0RA---_0RF1LB_1RC0RD_1RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9013_03 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD0RG_0LA---_1LF0LD_1LC1RB_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD0LG_0RA---_1RF0RD_1RC1LB_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9013_04 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD0RG_0LA---_1LF0LD_1LC1RB_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD0LG_0RA---_1RF0RD_1RC1LB_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9013_05 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD0RG_0LA---_1LF0LG_1LC1RB_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD0LG_0RA---_1RF0RG_1RC1LB_0RA0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9013_06 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD0RG_0LA---_1LF0LG_1LC1RB_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD0LG_0RA---_1RF0RG_1RC1LB_0RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_9013_07 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD0RG_0LA---_1LF0RC_0LA0LD_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD0LG_0RA---_1RF0LC_0RA0RD_0RA1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9013_08 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LA_0LA---_0LF0RA_1RG0LD_1LG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RA_0RA---_0RF0LA_1LG0RD_1RG1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9013_09 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LA_0LA---_0LF0RG_0RC0LD_1RB0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RA_0RA---_0RF0LG_0LC0RD_1LB0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9013_10 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LA_0LA---_0LF0RG_0RC0LD_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RA_0RA---_0RF0LG_0LC0RD_1LB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9013_11 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LA_0LA---_0LF0RG_0RC0LD_1RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RA_0RA---_0RF0LG_0LC0RD_1LB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9013_12 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LA_0LA---_0LF0RG_0RC0LD_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RA_0RA---_0RF0LG_0LC0RD_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9013_13 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LA_0LA---_0LF0RG_0RC0LD_1RB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RA_0RA---_0RF0LG_0LC0RD_1LB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_9013_14 : ~halts (TM_from_str "1RB1LE_0RC0LE_1LD1LA_0LA---_0LF0RG_0RC0LD_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC0RE_1RD1RA_0RA---_0RF0LG_0LC0RD_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
