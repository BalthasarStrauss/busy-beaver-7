(* CTL7D_5154.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5154) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5154_00 : ~halts (TM_from_str "1RB1LB_1RC0LA_1LD0RB_1RE1LE_0LG1LF_1LA0LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1RD0LB_1LE1RE_0RG1RF_1RA0RD_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5154_01 : ~halts (TM_from_str "1RB1LB_1RC0RB_0RD1LE_1LD0RE_0LA1LF_0LE1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_0LD1RE_1RD0LE_0RA1RF_0RE1RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5154_02 : ~halts (TM_from_str "1RB1LB_1RC1RG_1RD1LF_0RE0RA_1LE1LC_---0LG_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LG_1LD1RF_0LE0LA_1RE1RC_---0RG_0LD0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5154_03 : ~halts (TM_from_str "1RB1LC_0LA0LF_1RD1RB_1RF1RE_0RC---_0LG1LB_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RF_1LD1LB_1LF1LE_0LC---_0RG1RB_1RC1RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5154_04 : ~halts (TM_from_str "1RB1LC_0LA0RA_1RD1RG_1RE1RC_0RF1LG_0LG---_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LA_1LD1LG_1LE1LC_0LF1RG_0RG---_1RA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5154_05 : ~halts (TM_from_str "1RB1LC_0LA1LB_1RD1LB_---0RE_0RF1RG_1RG0LA_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RB_1LD1RB_---0LE_0LF1LG_1LG0RA_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5154_06 : ~halts (TM_from_str "1RB1LC_0LA1RA_1RD1LB_---0RE_1RF0RF_1LA0LG_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LA_1LD1RB_---0LE_1LF0LF_1RA0RG_1LC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5154_07 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LF_0RG1RE_0RB0RC_1RE0RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RF_0LG1LE_0LB0LC_1LE0LB_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5154_08 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD---_0LE1RB_1LA0LC_1LC0RG_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD---_0RE1LB_1RA0RC_1RC0LG_1LB0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5154_09 : ~halts (TM_from_str "1RB1LC_0RC1LD_1LD---_0LE1RF_1LA0LC_1RB0RG_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RD_1RD---_0RE1LF_1RA0RC_1LB0LG_1RC0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5154_10 : ~halts (TM_from_str "1RB1LC_0RC1RB_1RD0RA_0RE0LG_0LF---_1LA1LG_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LB_1LD0LA_0LE0RG_0RF---_1RA1RG_1RB1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5154_11 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD1LF_1RE0LG_1RB1RE_1RC0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD1RF_1LE0RG_1LB1LE_1LC0RA_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5154_12 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD1LF_1RE1LG_1RB1RE_1RC0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD1RF_1LE1RG_1LB1LE_1LC0RA_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5154_13 : ~halts (TM_from_str "1RB1LC_1LA0RC_1LD0RD_1LE1LG_0LF1LE_1RG0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1RD0LD_1RE1RG_0RF1RE_1LG0RB_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5154_14 : ~halts (TM_from_str "1RB1LC_1LA0RC_1LD0RD_1LE1LG_0LF1RF_1RG0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_1RD0LD_1RE1RG_0RF1LF_1LG0RB_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5154_15 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA1LF_1RG1RE_---0LF_1LD1LA_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA1RF_1LG1LE_---0RF_1RD1RA_1RE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5154_16 : ~halts (TM_from_str "1RB1LC_1LC1RB_1RF0LD_1LE0LB_0LB0LG_0RA0RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LB_1LF0RD_1RE0RB_0RB0RG_0LA0LF_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5154_17 : ~halts (TM_from_str "1RB1LC_1LC1RC_1RG0LD_1LE0LF_0LF0LE_0RA1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LC_1LG0RD_1RE0RF_0RF0RE_0LA1LB_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5154_18 : ~halts (TM_from_str "1RB1LC_1RC0RC_0RD0RE_1LD1LA_1RG0LF_0LE1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LC_0LD0LE_1RD1RA_1LG0RF_0RE1RA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5154_19 : ~halts (TM_from_str "1RB1LC_1RC0RE_0LD0RE_1LB1LC_1RG1RF_1LA0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_0RD0LE_1RB1RC_1LG1LF_1RA0LA_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5154_20 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LA0LD_1LC1RD_---0RF_1RG0LF_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RA0RD_1RC1LD_---0LF_1LG0RF_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5154_21 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LA1LD_1RE1RA_1RB0LA_---0RG_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RA1RD_1LE1LA_1LB0RA_---0LG_1LE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5154_22 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LD0RA_1RG0LE_1RF1LF_0LA0RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_0RD0LA_1LG0RE_1LF1RF_0RA0LD_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5154_23 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LA1RD_0RG0LB_0LF0RE_0RA0LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RA1LD_0LG0RB_0RF0LE_0LA0RD_1RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5154_24 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RA1LA_1LB0LE_0LF---_0LG0LD_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LB_1LA1RA_1RB0RE_0RF---_0RG0RD_1LD1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
