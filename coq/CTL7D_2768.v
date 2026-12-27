(* CTL7D_2768.v — 12 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2768) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2768_00 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RA1LD_1RE0LC_0LC0LE_0RE0RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LA1RD_1LE0RC_0RC0RE_0LE0LC_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2768_01 : ~halts (TM_from_str "1RB1RG_1RC---_0RD0LF_1RE1RC_1LF1RA_0LG0LF_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_0LD0RF_1LE1LC_1RF1LA_0RG0RF_1RC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2768_02 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LD1RF_1LE1LD_0LA1LB_0RA0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_1RD1LF_1RE1RD_0RA1RB_0LA0LE_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2768_03 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD1RA_1LE0LD_0LF0LB_1RF0RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD1LA_1RE0RD_0RF0RB_1LF0LB_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2768_04 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0RB_1RE1RA_1LB1LF_1LE0LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD0LB_1LE1LA_1RB1RF_1RE0RB_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2768_05 : ~halts (TM_from_str "1RB1RG_1RC0RE_1RD1RA_1RE1LF_0LE0LD_1RC1LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_1LD1LA_1LE1RF_0RE0RD_1LC1RD_---0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2768_06 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RE_1LE0LD_0LF1LE_1RA0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD0LE_1RE0RD_0RF1RE_1LA0RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2768_07 : ~halts (TM_from_str "1RB1RG_1RC0RF_1LD0RF_0LE0LD_1LF1LD_1RA0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LF_1RD0LF_0RE0RD_1RF1RD_1LA0RA_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2768_08 : ~halts (TM_from_str "1RB1RG_1RC1RA_0RD0LB_1RE0LG_0RF1RB_1LG---_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_0LD0RB_1LE0RG_0LF1LB_1RG---_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2768_09 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD0RE_1RB0LE_1LD0LF_1LE1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD0LE_1LB0RE_1RD0RF_1RE1RE_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2768_10 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD1RG_0LE0LD_1RF1LC_1RE---_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD1LG_0RE0RD_1LF1RC_1LE---_0LC0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2768_11 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD0LA_1LE0LE_1RF0LD_1RC0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD0RA_1RE0RE_1LF0RD_1LC0LE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
