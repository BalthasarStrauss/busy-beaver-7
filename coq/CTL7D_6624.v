(* CTL7D_6624.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6624) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6624_00 : ~halts (TM_from_str "1RB1LC_1LC0LE_---0LD_1LE0RF_1RF1LG_0LA0RD_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RE_---0RD_1RE0LF_1LF1RG_0RA0LD_0RA1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6624_01 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RD0LC_0RE0RB_0LB1RF_1RA---_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_1LD0RC_0LE0LB_0RB1LF_1LA---_1RD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6624_02 : ~halts (TM_from_str "1RB1LD_1RC---_1LA1RE_0LA0LE_0LF0RG_0RB1LC_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RA1LE_0RA0RE_0RF0LG_0LB1RC_0RF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6624_03 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RF_0LE0LG_1LF1RE_1RC0LD_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LF_0RE0RG_1RF1LE_1LC0RD_1RG0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6624_04 : ~halts (TM_from_str "1RB1LE_0RC0RE_1RD1LC_0LE0RG_1RC0LF_1LA1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LE_1LD1RC_0RE0LG_1LC0RF_1RA1RF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6624_05 : ~halts (TM_from_str "1RB1LE_0RC1RG_0LD1RB_1LE0RF_1LB0LF_1LB---_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_0RD1LB_1RE0LF_1RB0RF_1RB---_0LD0RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6624_06 : ~halts (TM_from_str "1RB1LE_1LC0RD_1RD0LC_1LA0RA_1RD0LF_0LG1LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1LD0RC_1RA0LA_1LD0RF_0RG1RC_---1RD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6624_07 : ~halts (TM_from_str "1RB1LF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_---0RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_---0LG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6624_08 : ~halts (TM_from_str "1RB1LF_0RC0LA_1RD---_1RE0LA_1LA0RE_0RB1LG_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RA_1LD---_1LE0RA_1RA0LE_0LB1RG_0RE0RE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6624_09 : ~halts (TM_from_str "1RB1LF_0RC0LA_1RD---_1RE0LB_1LA0RE_0RB1LG_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RA_1LD---_1LE0RB_1RA0LE_0LB1RG_0RE0RE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6624_10 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD0RA_1LE1RB_0LA1LC_0LE1LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_1LD0LA_1RE1LB_0RA1RC_0RE1RB_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6624_11 : ~halts (TM_from_str "1RB1LG_0LC1RF_1LB1RD_1RE1LF_0RC1LB_1LA0LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LF_1RB1LD_1LE1RF_0LC1RB_1RA0RD_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6624_12 : ~halts (TM_from_str "1RB1LG_1LB1RC_0RB1RD_0RE0LA_1LF0RF_1LC---_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB1LC_0LB1LD_0LE0RA_1RF0LF_1RC---_1RC0RG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6624_13 : ~halts (TM_from_str "1RB1LG_1LC1RE_---1LD_1LA1RD_0RF1RF_0LC1RA_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_---1RD_1RA1LD_0LF1LF_0RC1LA_0LG0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6624_14 : ~halts (TM_from_str "1RB1LG_1RC1RB_1LD1RE_0LA0LC_0RF---_1RD0RB_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LB_1RD1LE_0RA0RC_0LF---_1LD0LB_0RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6624_15 : ~halts (TM_from_str "1RB1RA_1LC0RA_1RE0LD_0LE0LA_0RB1LF_0LG1LE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1LE0RD_0RE0RA_0LB1RF_0RG1RE_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6624_16 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA1LD_1LC0LE_1LG1LB_0LD1RC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0LA1RD_1RC0RE_1RG1RB_0RD1LC_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6624_17 : ~halts (TM_from_str "1RB1RA_1LC1LE_0RA0LD_0LE1LF_0RF1LB_0LB1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_0LA0RD_0RE1RF_0LF1RB_0RB1LG_---0LC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6624_18 : ~halts (TM_from_str "1RB1RA_1LC1RG_0RA1LD_1LC1LE_1RA0RF_---0LB_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_0LA1RD_1RC1RE_1LA0LF_---0RB_0LE0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6624_19 : ~halts (TM_from_str "1RB1RA_1RC0RD_1LB0LF_1RF0LE_1LD0LF_1LD1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LD_1RB0RF_1LF0RE_1RD0RF_1RD1RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6624_20 : ~halts (TM_from_str "1RB1RA_1RC1LG_1LC0RD_0RA1LE_0LF---_0LD0LB_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RG_1RC0LD_0LA1RE_0RF---_0RD0RB_1RB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6624_21 : ~halts (TM_from_str "1RB1RB_1RC1RB_1LD1LE_---0LC_1LF0RA_1LA1LG_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LB_1RD1RE_---0RC_1RF0LA_1RA1RG_0RD0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6624_22 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0LG_0LE1RG_0RG1LF_0LE1LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0RG_0RE1LG_0LG1RF_0RE1RF_0LA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6624_23 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RA_0LE1RF_0RF1LE_0RA1LG_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LA_0RE1LF_0LF1RE_0LA1RG_0RE1LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6624_24 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RA_0LE1RG_0RA0LF_1LE1LF_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LA_0RE1LG_0LA0RF_1RE1RF_1RA1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
