(* SBC7_487.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 487) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_487_00 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_0LE0LA_0LB0LF_1LB1LD_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LG_0RE0RA_0RB0RF_1RB1RD_0LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_487_01 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_0LE0LA_0LB0LF_1LB1LD_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LG_0RE0RA_0RB0RF_1RB1RD_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_487_02 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_0LE0LA_0LB0LF_1LB1RE_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LG_0RE0RA_0RB0RF_1RB1LE_0LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_487_03 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_0LE0LA_0LB0LF_1LB1RE_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LG_0RE0RA_0RB0RF_1RB1LE_0LA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_487_04 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_0LE0LA_0LF0LF_1LB1LD_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LG_0RE0RA_0RF0RF_1RB1RD_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_487_05 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_0LE0LA_0LF0LF_1LB1LD_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LG_0RE0RA_0RF0RF_1RB1RD_0LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_487_06 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_0LE0LA_0LF0LF_1LB1LD_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LG_0RE0RA_0RF0RF_1RB1RD_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_487_07 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_0LE0LA_0LF0LF_1LB1LD_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LG_0RE0RA_0RF0RF_1RB1RD_0LA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_487_08 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_0LE0LA_0LF0RD_1LB1LD_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LG_0RE0RA_0RF0LD_1RB1RD_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_487_09 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_0LE0LA_0LF0RD_1LB1LD_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LG_0RE0RA_0RF0LD_1RB1RD_0LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_487_10 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_0LE0LA_0LF0RD_1LB1LD_0RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LG_0RE0RA_0RF0LD_1RB1RD_0LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_487_11 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_0LE0LA_0LF0RD_1LB1LD_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LG_0RE0RA_0RF0LD_1RB1RD_0LA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_487_12 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_0LE0LA_1RD0LF_1LB1LD_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LG_0RE0RA_1LD0RF_1RB1RD_0LA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_487_13 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_0LE0LA_1RD0LF_1LB1LD_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LG_0RE0RA_1LD0RF_1RB1RD_0LA1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_487_14 : ~halts (TM_from_str "1RB---_0RC1LD_1RD1RG_0LE0LF_0LB1LC_1RB1LB_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1RD_1LD1LG_0RE0RF_0RB1RC_1LB1RB_0LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
