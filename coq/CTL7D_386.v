(* CTL7D_386.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 386) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_386_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD---_0LA1LA_1LA0LA_1RB0RG_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD---_0RA1RA_1RA0RA_1LB0LG_0RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_386_01 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_1LF1LA_1RA0LA_1RG1RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LA_1RF1RA_1LA0RA_1LG1LE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_386_02 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LF_1LA1RG_1LA0LA_1RB1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0RF_1RA1LG_1RA0RA_1LB1LB_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_386_03 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RC_1LA0RD_1LA0LA_1RB0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1LC_1RA0LD_1RA0RA_1LB0LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_386_04 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RA_1LE0LA_1LF1LA_1RA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD0LA_1RE0RA_1RF1RA_1LA0RE_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_386_05 : ~halts (TM_from_str "1RB0LE_1RC0RG_0RD0RG_1LE0LA_1LF1LA_1RA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0LD0LG_1RE0RA_1RF1RA_1LA0RE_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_386_06 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_---1LA_1RF0LA_1RB---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LA_---1RA_1LF0RA_1LB---_0RA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_386_07 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_0LE1LA_1RF0LA_1RB---_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LA_0RE1RA_1LF0RA_1LB---_1RD1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_386_08 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_1RF1LC_0LC---_1LA1LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LA_1LF1RC_0RC---_1RA1RG_1LC0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_386_09 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RF_0LE0LA_1RA0LA_0RD1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LF_0RE0RA_1LA0RA_0LD1LA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_386_10 : ~halts (TM_from_str "1RB0LE_1RC1LA_0LD0RG_1RF1LB_1RD1LE_---0RD_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_0RD0LG_1LF1RB_1LD1RE_---0LD_1RG0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_386_11 : ~halts (TM_from_str "1RB0LE_1RC1LA_1RD1RG_1LB---_0LF0LC_1RA0LF_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_1LD1LG_1RB---_0RF0RC_1LA0RF_0LF0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_386_12 : ~halts (TM_from_str "1RB0LE_1RC1LD_0LB0RE_0LG1LB_1LG1RF_1RA0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_0RB0LE_0RG1RB_1RG1LF_1LA0RC_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_386_13 : ~halts (TM_from_str "1RB0LE_1RC1LD_0RD---_1LE1RG_0LE1LF_0RF0LB_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_0LD---_1RE1LG_0RE1RF_0LF0RB_1LA0LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_386_14 : ~halts (TM_from_str "1RB0LE_1RC1LE_0RD---_1LE0RF_1LA0LB_1RG0RA_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_0LD---_1RE0LF_1RA0RB_1LG0LA_0LA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_386_15 : ~halts (TM_from_str "1RB0LE_1RC1LE_0RD0RF_1LA0RE_0RF1LF_1LG0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_0LD0LF_1RA0LE_0LF1RF_1RG0RA_1RB---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_386_16 : ~halts (TM_from_str "1RB0LE_1RC1LE_0RD1RG_1LE1RB_1LF0LB_1RB0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_0LD1LG_1RE1LB_1RF0RB_1LB0LB_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_386_17 : ~halts (TM_from_str "1RB0LE_1RC1LE_1RD0RF_1LB0LA_0LA1LB_1RG0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_1LD0LF_1RB0RA_0RA1RB_1LG0LB_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_386_18 : ~halts (TM_from_str "1RB0LE_1RC1LE_1RD0RG_1LB0RE_0RF0LA_0LB---_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_1LD0LG_1RB0LE_0LF0RA_0RB---_0LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_386_19 : ~halts (TM_from_str "1RB0LE_1RC1LE_1RD1RF_0RE0RA_1LA0LB_0RD0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_1LD1LF_0LE0LA_1RA0RB_0LD0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_386_20 : ~halts (TM_from_str "1RB0LE_1RC1LE_1RD1RF_0RE0RA_1LA0LB_0RG0RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_1LD1LF_0LE0LA_1RA0RB_0LG0LD_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_386_21 : ~halts (TM_from_str "1RB0LE_1RC1LE_1RD1RG_1LB0RE_0RF0LA_0LB---_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_1LD1LG_1RB0LE_0LF0RA_0RB---_1RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_386_22 : ~halts (TM_from_str "1RB0LE_1RC1LF_0LD0RG_1LA1RD_0LD1LE_---1LB_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RF_0RD0LG_1RA1LD_0RD1RE_---1RB_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_386_23 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD---_1RE0RG_1RF1RG_0LB1LF_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD---_1LE0LG_1LF1LG_0RB1RF_0RG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_386_24 : ~halts (TM_from_str "1RB0LE_1RC1LF_0RD0RF_0LE---_1LB0LG_0RG1RA_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RF_0LD0LF_0RE---_1RB0RG_0LG1LA_1LF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
