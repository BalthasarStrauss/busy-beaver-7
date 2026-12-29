(* SBC7_2100.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2100) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2100_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RE_1LA1LF_1RB0RA_0RF0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LE_1RA1RF_1LB0LA_0LF0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2100_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RE_1LA1LF_1RB0RA_0RG---_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LE_1RA1RF_1LB0LA_0LG---_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2100_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RE_1LA1LF_1RB0RA_1RF0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LE_1RA1RF_1LB0LA_1LF0RG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2100_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RE_1LA1LF_1RB0RE_0RF0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LE_1RA1RF_1LB0LE_0LF0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2100_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RE_1LA1LF_1RB0RE_0RG---_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LE_1RA1RF_1LB0LE_0LG---_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2100_05 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RE_1LA1LF_1RB0RE_1RF0LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LE_1RA1RF_1LB0LE_1LF0RG_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2100_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RE_1LA1LG_0LF1RE_0RA0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LE_1RA1RG_0RF1LE_0LA0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2100_07 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RE_1LA1LG_0LF1RE_0RA0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LE_1RA1RG_0RF1LE_0LA0LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2100_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RE_1LA1LG_0LF1RE_1RE0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LE_1RA1RG_0RF1LE_1LE0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2100_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RE_1LA1LG_1RB0RF_1RB1LA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LE_1RA1RG_1LB0LF_1LB1RA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2100_10 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RE_1LA1LG_1RB0RF_1RB1LE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LE_1RA1RG_1LB0LF_1LB1RE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2100_11 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RE_1LA1LG_1RB0RF_1RB1LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LE_1RA1RG_1LB0LF_1LB1RF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2100_12 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RE_1LA1LG_1RB1RF_0LB0RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LE_1RA1RG_1LB1LF_0RB0LA_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2100_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RE_1LA1LG_1RB1RF_0LB0RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LE_1RA1RG_1LB1LF_0RB0LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2100_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RE_1LA1LG_1RB1RF_0LB1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LE_1RA1RG_1LB1LF_0RB1LF_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
