(* CTL7D_4280.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4280) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4280_00 : ~halts (TM_from_str "1RB0RF_0LC1RC_---1LD_1LE0RD_1LF0RA_1RG0LD_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LC_---1RD_1RE0LD_1RF0LA_1LG0RD_1LE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4280_01 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0LD_0RE1LA_1LF1RD_1LG1LG_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD0RD_0LE1RA_1RF1LD_1RG1RG_0RC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4280_02 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0RC_1RE1LA_1LF0LC_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD0LC_1LE1RA_1RF0RC_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4280_03 : ~halts (TM_from_str "1RB0RF_0RC0LC_1LD0LA_1LE0LG_1RA0LC_0RE0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RC_1RD0RA_1RE0RG_1LA0RC_0LE0LE_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4280_04 : ~halts (TM_from_str "1RB0RF_0RC0LD_1RD0LG_1RE1LG_1LF---_1RA1LB_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RD_1LD0RG_1LE1RG_1RF---_1LA1RB_1LF1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4280_05 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD0LE_1RE0RC_1LF1RB_1LD0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LG_1LD0RE_1LE0LC_1RF1LB_1RD0RF_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4280_06 : ~halts (TM_from_str "1RB0RF_0RC1LA_1LD0LA_1LE0LG_1LA0LC_0RE1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RA_1RD0RA_1RE0RG_1RA0RC_0LE1LA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4280_07 : ~halts (TM_from_str "1RB0RF_0RC1RG_1RD1LE_1LC0RA_0RF1LC_---0LD_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LG_1LD1RE_1RC0LA_0LF1RC_---0RD_1LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4280_08 : ~halts (TM_from_str "1RB0RF_1LB0LC_0LD1LB_1RE0RG_1RD0LF_1LE0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB0RC_0RD1RB_1LE0LG_1LD0RF_1RE0LA_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4280_09 : ~halts (TM_from_str "1RB0RF_1LB0RC_---0RD_1LE0LA_0LF1LE_1RG0LG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB0LC_---0LD_1RE0RA_0RF1RE_1LG0RG_1LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4280_10 : ~halts (TM_from_str "1RB0RF_1LC---_1LE0LD_0RC1RG_1RF1LC_1RD1RA_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RE0RD_0LC1LG_1LF1RC_1LD1LA_0RE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4280_11 : ~halts (TM_from_str "1RB0RF_1LC---_1RA1LD_0LE0LG_1LC1LE_1RA1LF_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LA1RD_0RE0RG_1RC1RE_1LA1RF_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4280_12 : ~halts (TM_from_str "1RB0RF_1LC0LF_1RB1LD_0LE0LC_1RA0LG_1RA1RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_1LB1RD_0RE0RC_1LA0RG_1LA1LE_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4280_13 : ~halts (TM_from_str "1RB0RF_1LC0LG_1LA1RD_0RB1LE_---0LF_1RD0LD_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_1RA1LD_0LB1RE_---0RF_1LD0RD_0LF1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4280_14 : ~halts (TM_from_str "1RB0RF_1LC0RE_---0LD_1LA1LG_1RA1RF_1RA0LG_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_---0RD_1RA1RG_1LA1LF_1LA0RG_1RF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4280_15 : ~halts (TM_from_str "1RB0RF_1LC0RE_---1LD_1LE0LA_1RA1LG_1LD1RA_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_---1RD_1RE0RA_1LA1RG_1RD1LA_0RC0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4280_16 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LA1LD_0LC0LF_1LC1RG_1RA0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RA1RD_0RC0RF_1RC1LG_1LA0RB_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4280_17 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RA1LD_0LC0LG_1LG1RF_0LF1RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1LA1RD_0RC0RG_1RG1LF_0RF1LB_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4280_18 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LF0LD_0LE1LC_1LB0LF_1RA0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_0RF0RD_0RE1RC_1RB0RF_1LA0RG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4280_19 : ~halts (TM_from_str "1RB0RF_1LC0RG_---0LD_0RE1LD_1LF0LA_1RA0LF_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_---0RD_0LE1RD_1RF0RA_1LA0RF_0LC1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4280_20 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RE0LD_0LC1LG_0RC1LF_---0RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1LE0RD_0RC1RG_0LC1RF_---0LG_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4280_21 : ~halts (TM_from_str "1RB0RF_1LC1LB_0LD0LC_1RD0RE_1LA0RA_1RG1LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0RD0RC_1LD0LE_1RA0LA_1LG1RC_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4280_22 : ~halts (TM_from_str "1RB0RF_1LC1LF_1RA1LD_0RE1RG_1LG0LB_0RD---_0LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RF_1LA1RD_0LE1LG_1RG0RB_0LD---_0RE1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4280_23 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0LG1LA_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4280_24 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LF0LD_1LA0LD_0RA---_1LG1LC_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0RF0RD_1RA0RD_0LA---_1RG1RC_1LG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
