(* SBC7_3370.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3370) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3370_00 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA1RG_0RC1LD_0RD1RB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3370_01 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA1RG_0RC1LD_0RD1RE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_3370_02 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA1RG_0RC1RD_0RD1RB_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_3370_03 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA1RG_0RC1RD_0RD1RE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_3370_04 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RG_0LA---_1LF0RA_1LA0LD_0RC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1RD1LG_0RA---_1RF0LA_1RA0RD_0LC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3370_05 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RG_0LA0RB_1RF0LB_1LB---_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3370_06 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RG_0LA0RB_1RF0LB_1LB---_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3370_07 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RG_0LA0RB_1RF0LB_1LB---_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3370_08 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RG_0LA0RB_1RF0LB_1LB---_0RD1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3370_09 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RG_0LA0RB_1RF0LB_1LB---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3370_10 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RG_0LA0RB_1RF1LD_1LB---_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3370_11 : ~halts (TM_from_str "1RB0LE_0RC0RE_1LD1RG_0LA0RB_1RF1LD_1LB---_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_3370_12 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD---_0LA0RG_1LF0RA_1LA0LD_1LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD---_0RA0LG_1RF0LA_1RA0RD_1RE0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_3370_13 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD---_0LA0RG_1LF0RA_1LA0LD_1LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD---_0RA0LG_1RF0LA_1RA0RD_1RE1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_3370_14 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD---_0LA1RG_1LF0RA_1LA0LD_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD---_0RA1LG_1RF0LA_1RA0RD_1RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.
