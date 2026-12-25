(* CTL7D_354.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 354) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_354_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RD_1RA0LA_1RC1LE_1LC1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LD_1LA0RA_1LC1RE_1RC1LG_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_354_01 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RE_1LA0LC_1LC0RG_1RD0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LE_1RA0RC_1RC0LG_1LD0LA_0LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_354_02 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RA_0LE1LE_0LF0LD_0RG1RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1LA_0RE1RE_0RF0RD_0LG1LC_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_354_03 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RG_---1LA_1RF0LA_1LG1RB_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1LG_---1RA_1LF0RA_1RG1LB_0RE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_354_04 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LF_1LA1RG_1LA0LA_1RB1RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0RF_1RA1LG_1RA0RA_1LB1LB_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_354_05 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0RG_1RE0RA_1LA0LE_1RD---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0LG_1LE0LA_1RA0RE_1LD---_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_354_06 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1LD_1LA0RE_1LA0LA_1RB0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1RD_1RA0LE_1RA0RA_1LB0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_354_07 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1LF_1LA1RG_1LA0LA_1RB0RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1RF_1RA1LG_1RA0RA_1LB0LC_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_354_08 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RC_1LA0RE_1LA0LA_1RB1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1LC_1RA0LE_1RA0RA_1LB1LG_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_354_09 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RE_1LA1LD_1LG0LD_1RA0RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1LE_1RA1RD_1RG0RD_1LA0LD_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_354_10 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RE_1LE---_1RA1LB_1RA0LG_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1LE_1RE---_1LA1RB_1LA0RG_1RF1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_354_11 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD1LC_0LB1LA_1LF1RF_0LG---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0RD1RC_0RB1RA_1RF1LF_0RG---_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_354_12 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD---_1RF1LA_0RC0LA_0LE0LD_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD---_1LF1RA_0LC0RA_0RE0RD_1LB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_354_13 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0LE_1RE0LD_0LF0RF_0RA0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0RE_1LE0RD_0RF0LF_0LA0RC_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_354_14 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0LE_1RE0LD_0LF0RF_0RA0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0RE_1LE0RD_0RF0LF_0LA0RC_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_354_15 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RA_0RE1LA_1RF0LA_1RB---_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LA_0LE1RA_1LF0RA_1LB---_1RD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_354_16 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD1RF_---0LA_1RC1LG_0RA0RB_0RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD1LF_---0RA_1LC1RG_0LA0LB_0LD1RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_354_17 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD1RF_0RF0LE_0LG0LD_1LB---_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD1LF_0LF0RE_0RG0RD_1RB---_1LG1LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_354_18 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0LA_1LA0RC_1RF1LC_0RA1LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0RA_1RA0LC_1LF1RC_0LA1RD_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_354_19 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0LE_1LA0RA_0LD1LF_1LC0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0RE_1RA0LA_0RD1RF_1RC0RF_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_354_20 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RA_1LD0LA_0RF1LF_1RD1LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0LA_1RD0RA_0LF1RF_1LD1RC_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_354_21 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RA_1RE0LA_1LF1RE_0RF0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0LA_1LE0RA_1RF1LE_0LF0RA_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_354_22 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RA_1RE0LA_1LF1RE_1RC0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0LA_1LE0RA_1RF1LE_1LC0RA_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_354_23 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RF_0RE---_1LF1LE_1LA1LB_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0LF_0LE---_1RF1RE_1RA1RB_1LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_354_24 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD0RF_1RE1RA_1LA1LC_0LA0LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD0LF_1LE1LA_1RA1RC_0RA0RF_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
