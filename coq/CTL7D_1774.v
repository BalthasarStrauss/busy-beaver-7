(* CTL7D_1774.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1774) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1774_00 : ~halts (TM_from_str "1RB1RB_1LC0RG_0RE0LD_1RC1LF_---1RA_0RF0LA_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LG_0LE0RD_1LC1RF_---1LA_0LF0RA_1LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1774_01 : ~halts (TM_from_str "1RB1RB_1RC0RA_1LD0LA_0LF1LE_1LG0LD_1LA0RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_1RD0RA_0RF1RE_1RG0RD_1RA0LD_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1774_02 : ~halts (TM_from_str "1RB1RC_0LA1RB_0RD0RF_1LE0RG_1LA0LD_---0LD_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LB_0LD0LF_1RE0LG_1RA0RD_---0RD_1RD0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1774_03 : ~halts (TM_from_str "1RB1RC_0LB0RC_1LD0RF_1RA0LE_0RC0LD_1RA0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RB0LC_1RD0LF_1LA0RE_0LC0RD_1LA0LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1774_04 : ~halts (TM_from_str "1RB1RC_0LC---_0LE0RD_1LE1RA_1LF0RF_1RA0LG_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_0RE0LD_1RE1LA_1RF0LF_1LA0RG_0LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1774_05 : ~halts (TM_from_str "1RB1RC_0LC---_1LF0RD_1RE0LG_1LF0RA_1LD1LF_0LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RF0LD_1LE0RG_1RF0LA_1RD1RF_0RF0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1774_06 : ~halts (TM_from_str "1RB1RC_0LC---_1LG0RD_1LE1RA_1LF0LF_1RA0LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RG0LD_1RE1LA_1RF0RF_1LA0RE_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1774_07 : ~halts (TM_from_str "1RB1RC_0LC---_1RE0RD_0RE0RF_1LF1RA_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1LE0LD_0LE0LF_1RF1LA_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1774_08 : ~halts (TM_from_str "1RB1RC_0LC0RA_1RA1RD_1LE0LG_---0LF_1LG0LG_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LA_1LA1LD_1RE0RG_---0RF_1RG0RG_1LB1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1774_09 : ~halts (TM_from_str "1RB1RC_0LC1LA_0LD1LC_1RE0LE_0RF1LG_1LA0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RA_0RD1RC_1LE0RE_0LF1RG_1RA0LC_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1774_10 : ~halts (TM_from_str "1RB1RC_0LC1RG_0LB0RD_1LE1RA_1LF0LF_1RA0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1LG_0RB0LD_1RE1LA_1RF0RF_1LA0RE_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1774_11 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RG_1LE1LD_1LF0LE_0LA1RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD1LG_1RE1RD_1RF0RE_0RA1LG_1RC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1774_12 : ~halts (TM_from_str "1RB1RC_0RC0LE_1RD1RA_1LE0LE_1LG0LF_1LD0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RE_1LD1LA_1RE0RE_1RG0RF_1RD0LA_0LF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1774_13 : ~halts (TM_from_str "1RB1RC_0RC0RG_1RD1RE_1LE0RA_1RA0LF_0LE1LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_1LD1LE_1RE0LA_1LA0RF_0RE1RE_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1774_14 : ~halts (TM_from_str "1RB1RC_1LA---_0RE1LD_1LA0LE_1LF0LC_1RG1LF_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA---_0LE1RD_1RA0RE_1RF0RC_1LG1RF_1RC0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1774_15 : ~halts (TM_from_str "1RB1RC_1LA0LE_1RC0RD_0LE1RF_0RB1LF_1RG1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_1LC0LD_0RE1LF_0LB1RF_1LG1RE_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1774_16 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RF1LD_---0LE_0RB0LC_1LA1LG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LA_1LF1RD_---0RE_0LB0RC_1RA1RG_0RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1774_17 : ~halts (TM_from_str "1RB1RC_1LA0RC_0RA0LD_0LF1RE_1LC0RC_0LE1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LC_0LA0RD_0RF1LE_1RC0LC_0RE1RG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1774_18 : ~halts (TM_from_str "1RB1RC_1LA1RE_1RF1LD_1LA0LD_0RF---_1RG0LA_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LE_1LF1RD_1RA0RD_0LF---_1LG0RA_1LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1774_19 : ~halts (TM_from_str "1RB1RC_1LA1RG_1LD0LD_1RE0LC_1RF0RD_1LC0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_1RD0RD_1LE0RC_1LF0LD_1RC0LA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1774_20 : ~halts (TM_from_str "1RB1RC_1LB1LA_1RA1RD_0RE1LE_---0RF_0RC1LG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB1RA_1LA1LD_0LE1RE_---0LF_0LC1RG_0RF1RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1774_21 : ~halts (TM_from_str "1RB1RC_1LC---_0RA1LD_0LE0RF_1RC1LD_0LG1RG_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_0LA1RD_0RE0LF_1LC1RD_0RG1LG_0RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1774_22 : ~halts (TM_from_str "1RB1RC_1LC0LE_1RD0LB_1RG1RA_1LB1RF_0RE0RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RE_1LD0RB_1LG1LA_1RB1LF_0LE0LB_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1774_23 : ~halts (TM_from_str "1RB1RC_1LC0RA_0LF0LD_1LE0LA_1RB1LD_---1LG_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_0RF0RD_1RE0RA_1LB1RD_---1RG_0LB1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1774_24 : ~halts (TM_from_str "1RB1RC_1LC0RC_1LD0RA_0LE1LC_0LF1LG_1RA0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LC_1RD0LA_0RE1RC_0RF1RG_1LA0RD_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
