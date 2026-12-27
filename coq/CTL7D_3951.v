(* CTL7D_3951.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3951) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3951_00 : ~halts (TM_from_str "1RB0LF_1RC0RF_0RD1RG_1LE1LD_0LA0RB_1RA1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_0LD1LG_1RE1RD_0RA0LB_1LA1RD_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3951_01 : ~halts (TM_from_str "1RB0LF_1RC0RF_1RD0RG_1RE0LD_1LF0RF_1RA1LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1LD0LG_1LE0RD_1RF0LF_1LA1RD_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3951_02 : ~halts (TM_from_str "1RB0LF_1RC1LG_1LD0RA_0RC1LE_0LF1LC_1LB---_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_1RD0LA_0LC1RE_0RF1RC_1RB---_0LE1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3951_03 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD0LG_0RB1LE_---0LC_1RB0RA_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD0RG_0LB1RE_---0RC_1LB0LA_1RF1RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3951_04 : ~halts (TM_from_str "1RB0LF_1RC1RF_1RD0LC_1LE1RG_1LA1LE_1RB0RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1LD0RC_1RE1LG_1RA1RE_1LB0LB_---1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3951_05 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD---_0LB0LE_0RA1RF_1LA0LA_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD---_0RB0RE_0LA1LF_1RA0RA_1RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3951_06 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RA_1RE1RD_1LA0LD_0RB0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD0LA_1LE1LD_1RA0RD_0LB0RE_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3951_07 : ~halts (TM_from_str "1RB0LG_0LB1LC_0RD1LC_0LE1LD_1RF0LF_1RA1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB1RC_0LD1RC_0RE1RD_1LF0RF_1LA1RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3951_08 : ~halts (TM_from_str "1RB0LG_0LB1LC_1RD1LE_0LE1LD_1RF---_0RA0RF_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB1RC_1LD1RE_0RE1RD_1LF---_0LA0LF_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3951_09 : ~halts (TM_from_str "1RB0LG_0LC0RA_0RE1RD_1LE---_1LG1RF_0RC1RE_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_0LE1LD_1RE---_1RG1LF_0LC1LE_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3951_10 : ~halts (TM_from_str "1RB0LG_0LC0RA_1RD0LD_1RE0LC_1LD0RF_0RB---_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_1LD0RD_1LE0RC_1RD0LF_0LB---_1LG0LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3951_11 : ~halts (TM_from_str "1RB0LG_0LC0RD_1RA1LA_1RE---_1LF0RB_0LA0LG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_1LA1RA_1LE---_1RF0LB_0RA0RG_1RE0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3951_12 : ~halts (TM_from_str "1RB0LG_0LC1RB_1LF1RD_1LE0RB_---1LC_0RA1LA_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LB_1RF1LD_1RE0LB_---1RC_0LA1RA_1RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3951_13 : ~halts (TM_from_str "1RB0LG_0RC---_0RD1RF_0LE1LF_1LC1LE_0LA0RA_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_0LD1LF_0RE1RF_1RC1RE_0RA0LA_1RD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3951_14 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RG_1LE0LA_1RF0LD_1LG1RB_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LG_1RE0RA_1LF0RD_1RG1LB_0RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3951_15 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1LC_0RE1LA_1LF0LB_1LC---_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD1RC_0LE1RA_1RF0RB_1RC---_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3951_16 : ~halts (TM_from_str "1RB0LG_0RC0RA_0RD1RF_1RE1LG_1LC---_0LB1LD_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0LD1LF_1LE1RG_1RC---_0RB1RD_1RA0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3951_17 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RE_1LE0RE_1LF0LC_0RB0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0LE_1RE0LE_1RF0RC_0LB0RA_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3951_18 : ~halts (TM_from_str "1RB0LG_0RC0RE_1RD1RE_1LC---_1RF0LB_0LA0RA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1LD1LE_1RC---_1LF0RB_0RA0LA_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3951_19 : ~halts (TM_from_str "1RB0LG_0RC1RA_0LD0RF_0LE---_1LA1LF_1LC0LE_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_0RD0LF_0RE---_1RA1RF_1RC0RE_0LC0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3951_20 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LC1RD_1RA1LE_---0LF_0LD0LG_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RC1LD_1LA1RE_---0RF_0RD0RG_1RB0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3951_21 : ~halts (TM_from_str "1RB0LG_1LB1LC_1RD1RA_0RF0RE_---0LC_1LB1RC_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB1RC_1LD1LA_0LF0LE_---0RC_1RB1LC_0LA1RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3951_22 : ~halts (TM_from_str "1RB0LG_1LC---_1LD0LC_0LE0RC_1RF1LE_0RA1RD_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1RD0RC_0RE0LC_1LF1RE_0LA1LD_1LG0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3951_23 : ~halts (TM_from_str "1RB0LG_1LC---_1LD0LD_1RE0RG_0RF1LA_1LC1RE_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1RD0RD_1LE0LG_0LF1RA_1RC1LE_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3951_24 : ~halts (TM_from_str "1RB0LG_1LC---_1RF0LD_1RE0LD_0RC0LF_1RA1RF_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1LF0RD_1LE0RD_0LC0RF_1LA1LF_1RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
