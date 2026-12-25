(* CTL7D_228.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 228) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_00 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LC1LA_0LG1LE_1RF---_0RF0RB_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_0RC1RA_0RG1RE_1LF---_0LF0LB_0RD1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_01 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RE1LA_0RA0RC_1LE0LF_1LG---_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_0LE1RA_0LA0LC_1RE0RF_1RG---_1RD0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_02 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RE1LA_0RA0RC_1LE0LF_1LG---_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_0LE1RA_0LA0LC_1RE0RF_1RG---_1LC0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_03 : ~halts (TM_from_str "1RB0LA_1LC0RD_0RG1LD_0RE0LC_1RC0LF_1RA0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_0LG1RD_0LE0RC_1LC0RF_1LA0RA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_04 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LA0LC_1RE---_1RF1RE_0RG1LE_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1RA0RC_1LE---_1LF1LE_0LG1RE_1LB1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_05 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LA1LC_0RG1RE_---1RF_0RA1RD_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1RA1RC_0LG1LE_---1LF_0LA1LD_1RD1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_06 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LA1LC_1LF1RE_1RG1RB_1LB---_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1RA1RC_1RF1LE_1LG1LB_1RB---_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_07 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LG1RD_0RC0LE_0RG1LF_0RC1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1RG1LD_0LC0RE_0LG1RF_0LC1RG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_08 : ~halts (TM_from_str "1RB0LA_1LC0RE_---0LD_1LA0LG_1RE1RF_1LF0LC_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_---0RD_1RA0RG_1LE1LF_1RF0RC_0LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_09 : ~halts (TM_from_str "1RB0LA_1LC0RE_---1LD_1LA0LF_1RA1RE_1LC0LG_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_---1RD_1RA0RF_1LA1LE_1RC0RG_1RC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_10 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LD0LD_1LA0LG_1RF1LA_0LF0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RD0RD_1RA0RG_1LF1RA_0RF0LB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_11 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LD0LD_1LA0LG_1RF1LA_0LF0RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RD0RD_1RA0RG_1LF1RA_0RF0LB_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_12 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LD0LD_1LA0LG_1RF1LA_1LC0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RD0RD_1RA0RG_1LF1RA_1RC0LB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_13 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LD0LD_1LA1LG_1RF1LA_0LD0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RD0RD_1RA1RG_1LF1RA_0RD0LB_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_14 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LD0LD_1LA1LG_1RF1LA_0LF0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RD0RD_1RA1RG_1LF1RA_0RF0LB_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_15 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LD0LD_1LA1LG_1RF1LA_1LC0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RD0RD_1RA1RG_1LF1RA_1RC0LB_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_228_16 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LG0LD_0LE0LF_1RA0RB_1LA0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RG0RD_0RE0RF_1LA0LB_1RA0RF_0RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_17 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LG1LD_1LA0LF_1RA1RE_1LC0LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RG1RD_1RA0RF_1LA1LE_1RC0RC_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_18 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LG1LD_1LA0LF_1RA1RE_1LC0LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RG1RD_1RA0RF_1LA1LE_1RC0RC_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_19 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LG1LD_1LA0RG_1RE0RF_---1RD_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RG1RD_1RA0LG_1LE0LF_---1LD_0LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_20 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RA0LD_1LA0LG_1RF1LA_0LD0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0LA0RD_1RA0RG_1LF1RA_0RD0LB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_21 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RA0LD_1LA0LG_1RF1LA_0LF0RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0LA0RD_1RA0RG_1LF1RA_0RF0LB_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_22 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RA0LD_1LA1LG_1RF1LA_0LD0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0LA0RD_1RA1RG_1LF1RA_0RD0LB_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_23 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RA0LD_1LA1LG_1RF1LA_0LF0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0LA0RD_1RA1RG_1LF1RA_0RF0LB_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_228_24 : ~halts (TM_from_str "1RB0LA_1LC0RE_0RA0LD_1LA1LG_1RF1LA_1LC0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0LA0RD_1RA1RG_1LF1RA_1RC0LB_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
