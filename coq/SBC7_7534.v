(* SBC7_7534.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7534) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7534_00 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1RB_0LA0RF_0LD0RA_---1LG_1RF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1LB_0RA0LF_0RD0LA_---1RG_1LF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7534_01 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1RB_0LA0RF_0LD0RA_---1RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1LB_0RA0LF_0RD0LA_---1LG_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7534_02 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1RB_0LA0RF_0LD0RA_---1RG_0RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1LB_0RA0LF_0RD0LA_---1LG_0LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7534_03 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1RB_0LA0RF_0LD0RA_---1RG_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1LB_0RA0LF_0RD0LA_---1LG_1RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7534_04 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1RB_0LA0RF_0LD0RA_0LG0LF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1LB_0RA0LF_0RD0LA_0RG0RF_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7534_05 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1RB_0LA0RF_0LD0RA_0LG1RF_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1LB_0RA0LF_0RD0LA_0RG1LF_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7534_06 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1RB_0LA0RF_0LD0RA_0RE0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1LB_0RA0LF_0RD0LA_0LE0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7534_07 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1RB_0LA0RF_0LD1LF_0RD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1LB_0RA0LF_0RD1RF_0LD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7534_08 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1RB_0LA0RF_0LD1LF_0RD1RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1LB_0RA0LF_0RD1RF_0LD1LG_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7534_09 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1RB_0LA0RF_0LD1RC_---1RG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1LB_0RA0LF_0RD1LC_---1LG_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7534_10 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1RB_0LA0RF_0LD1RC_---1RG_0LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1LB_0RA0LF_0RD1LC_---1LG_0RG1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7534_11 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1RB_0LA0RF_0LD1RC_---1RG_0RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1LB_0RA0LF_0RD1LC_---1LG_0LC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7534_12 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1RB_0LA0RF_0LD1RC_0LG1RF_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1LB_0RA0LF_0RD1LC_0RG1LF_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7534_13 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1RB_0LA0RF_0LD1RF_0LG0LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1LB_0RA0LF_0RD1LF_0RG0RE_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7534_14 : ~halts (TM_from_str "1RB1LC_0RC0LE_1LD1RB_0LA0RF_0LD1RF_1LG0LE_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_1RD1LB_0RA0LF_0RD1LF_1RG0RE_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
