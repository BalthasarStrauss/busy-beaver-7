(* CTL7D_2716.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2716) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2716_00 : ~halts (TM_from_str "1RB0RF_1RC0RE_1LD0LD_0LE1LC_1RA0RC_0LE1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LE_1RD0RD_0RE1RC_1LA0LC_0RE1LG_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2716_01 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD1RA_1LE0LD_1RA0LB_1RC1LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD1LA_1RE0RD_1LA0RB_1LC1RB_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2716_02 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LD1RA_1LE0LD_1LB1LE_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LD_1RD1LA_1RE0RD_1RB1RE_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2716_03 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD---_1LE0LF_1LF1LD_1RA0LE_1RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1LD---_1RE0RF_1RF1RD_1LA0RE_1LF0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2716_04 : ~halts (TM_from_str "1RB0RG_0LC---_1LE1LD_1LC0LA_1RF0LC_0RA1RG_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_1RE1RD_1RC0RA_1LF0RC_0LA1LG_1LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2716_05 : ~halts (TM_from_str "1RB0RG_0LC0RD_---1LA_1RE1RB_1LF0LG_1LG1LB_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LD_---1RA_1LE1LB_1RF0RG_1RG1RB_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2716_06 : ~halts (TM_from_str "1RB0RG_0LC1RA_1LD1LC_1LE0LF_0RF---_1RA0RB_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LA_1RD1RC_1RE0RF_0LF---_1LA0LB_1LF1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2716_07 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LA1LD_1LC0LC_1RF0RB_1RC1RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LE_1RA1RD_1RC0RC_1LF0LB_1LC1LA_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2716_08 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0LE_1LE1LG_1RF0LC_1RG0LF_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD0RE_1RE1RG_1LF0RC_1LG0RF_1LC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2716_09 : ~halts (TM_from_str "1RB0RG_0RC0RA_0LC1RD_1RE1LB_1LF---_1LA1LG_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_0RC1LD_1LE1RB_1RF---_1RA1RG_1RC0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2716_10 : ~halts (TM_from_str "1RB0RG_0RC0RE_1RD---_1LE1LG_1RF1LD_1RG0LF_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_1LD---_1RE1RG_1LF1RD_1LG0RF_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2716_11 : ~halts (TM_from_str "1RB0RG_0RC1LC_1RD1RE_1LB0LD_0RA1RF_0RB1LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RC_1LD1LE_1RB0RD_0LA1LF_0LB1RD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2716_12 : ~halts (TM_from_str "1RB0RG_0RC1LG_0RD0LC_1RE0RF_1LF1RA_---0LG_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RG_0LD0RC_1LE0LF_1RF1LA_---0RG_1RD1RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2716_13 : ~halts (TM_from_str "1RB0RG_1LC---_1LD1LC_1LE0RC_0LF0LE_1RF0RG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RD1RC_1RE0LC_0RF0RE_1LF0LG_1RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2716_14 : ~halts (TM_from_str "1RB0RG_1LC---_1LF0LD_1RE0LC_0LF0RA_0RG1RG_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RF0RD_1LE0RC_0RF0LA_0LG1LG_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2716_15 : ~halts (TM_from_str "1RB0RG_1LC0LF_1LG1RD_---0LE_0LF1LE_1RC1LF_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_1RG1LD_---0RE_0RF1RE_1LC1RF_1LA1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2716_16 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD1LB_0LE1RF_0RF1LA_1LA---_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RD1RB_0RE1LF_0LF1RA_1RA---_0LE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2716_17 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LA1LB_1RA0LE_1LE1LF_0LC---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_1RA1RB_1LA0RE_1RE1RF_0RC---_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2716_18 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LA0LD_1LC1LA_1RF0RA_1LA0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RA0RD_1RC1RA_1LF0LA_1RA0LD_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2716_19 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LD_1RA0LC_1RF0LG_1RD1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RD_1LA0RC_1LF0RG_1LD1LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2716_20 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD0LD_1RA0LC_0RF0LE_0LC0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LD0RD_1LA0RC_0LF0RE_0RC0RD_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2716_21 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RF0LD_1RA0LC_1RF1RD_0LE0LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LF0RD_1LA0RC_1LF1LD_0RE0RA_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2716_22 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LA1LD_1RE---_0LC1LE_1RG1RB_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1RA1RD_1LE---_0RC1RE_1LG1LB_0LE1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2716_23 : ~halts (TM_from_str "1RB0RG_1LC1LC_1RF0LD_1RA0LE_1RC1LD_0RA1RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RC_1LF0RD_1LA0RE_1LC1RD_0LA1LE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2716_24 : ~halts (TM_from_str "1RB0RG_1LC1LG_1RF1LD_1LE0RC_0LC1LB_0RA---_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RG_1LF1RD_1RE0LC_0RC1RB_0LA---_0RE1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
