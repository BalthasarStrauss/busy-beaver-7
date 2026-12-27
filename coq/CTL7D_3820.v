(* CTL7D_3820.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3820) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3820_00 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RA_1LE0RG_1LF0LF_1RC0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0LA_1RE0LG_1RF0RF_1LC0RA_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3820_01 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RG1RD_1LE0RA_1LA1LE_0LE1RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LC_1LG1LD_1RE0LA_1RA1RE_0RE1LF_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3820_02 : ~halts (TM_from_str "1RB0LF_0LC0RE_1RD0LB_1LE1RA_0RA1LC_0LG1LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LE_1LD0RB_1RE1LA_0LA1RC_0RG1RF_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3820_03 : ~halts (TM_from_str "1RB0LF_0LC1LA_1LD1LB_0RE1LA_1RE0RA_1RD0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RA_1RD1RB_0LE1RA_1LE0LA_1LD0RG_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3820_04 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LB0LD_1LA1LD_1RA0RC_---0LG_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LE_1RB0RD_1RA1RD_1LA0LC_---0RG_1LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3820_05 : ~halts (TM_from_str "1RB0LF_0RC---_0LD1RG_1RE0LG_1RF1LE_1LE0LD_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_0RD1LG_1LE0RG_1LF1RE_1RE0RD_0LA1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3820_06 : ~halts (TM_from_str "1RB0LF_0RC0RA_0RD1RG_1LE0LD_1LA0LG_1LA1LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0LD1LG_1RE0RD_1RA0RG_1RA1RC_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3820_07 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RD_1RE1LG_0LA0RA_1LA1LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LD_1LE1RG_0RA0LA_1RA1RF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3820_08 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD1RB_1LE---_0LF0LA_1RD1RG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD1LB_1RE---_0RF0RA_1LD1LG_0RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3820_09 : ~halts (TM_from_str "1RB0LF_0RC1LC_0RD1RG_1RE0LE_1LA1LE_0LE1RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RC_0LD1LG_1LE0RE_1RA1RE_0RE1LC_---0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3820_10 : ~halts (TM_from_str "1RB0LF_0RC1RB_0RD0RA_0RE---_1LE0LF_1LG0RD_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_0LD0LA_0LE---_1RE0RF_1RG0LD_0RA1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3820_11 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA---_0RE1RA_1LF1RD_1LG1LA_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA---_0LE1LA_1RF1LD_1RG1RA_0LE1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3820_12 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD1RG_1LE0RF_1RF1LF_1RA0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1LD1LG_1RE0LF_1LF1RF_1LA0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3820_13 : ~halts (TM_from_str "1RB0LF_0RC1RG_0LD---_0RE0RA_1LF1RB_1LA0LA_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0RD---_0LE0LA_1RF1LB_1RA0RA_0RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3820_14 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD0RD_0RE1LF_1RA1LF_0LD0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1RD0LD_0LE1RF_1LA1RF_0RD0RF_0LE---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3820_15 : ~halts (TM_from_str "1RB0LF_1LC---_---0RD_1RE1LD_1RG1LA_1RE0LE_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_---0LD_1LE1RD_1LG1RA_1LE0RE_1RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3820_16 : ~halts (TM_from_str "1RB0LF_1LC0LB_0RD1LA_---1RE_1LF1RE_1RE0LG_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RB_0LD1RA_---1LE_1RF1LE_1LE0RG_1LC1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3820_17 : ~halts (TM_from_str "1RB0LF_1LC0LE_1LG1LD_0RB1LA_0RF---_1RD0LD_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_1RG1RD_0LB1RA_0LF---_1LD0RD_1LD0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3820_18 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LF0RD_---0RE_1RC0RF_1LG1LC_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RF0LD_---0LE_1LC0LF_1RG1RC_1RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3820_19 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LF0RD_1RB1RE_0RC0RG_1LA0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RF0LD_1LB1LE_0LC0LG_1RA0RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3820_20 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RE0LD_0LE1LC_1LA1RA_1LA1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1LE0RD_0RE1RC_1RA1LA_1RA1RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3820_21 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RE1LD_0LC0LG_0LA0RA_1LA0LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1LE1RD_0RC0RG_0RA0LA_1RA0RF_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3820_22 : ~halts (TM_from_str "1RB0LF_1LC0RC_0LG1RD_1LC1RE_1LA0RE_0LA0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_0RG1LD_1RC1LE_1RA0LE_0RA0RD_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3820_23 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LF0LD_1LE1RF_1LC1LG_1LA0RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RF0RD_1RE1LF_1RC1RG_1RA0LB_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3820_24 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LB_1LE0LG_0RA0LB_1RE0RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RB_1RE0RG_0LA0RB_1LE0LF_0RF---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
