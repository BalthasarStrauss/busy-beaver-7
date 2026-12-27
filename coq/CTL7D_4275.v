(* CTL7D_4275.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4275) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4275_00 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE0LD_0RB1LA_1LA---_1LG0LD_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE0RD_0LB1RA_1RA---_1RG0RD_1RD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4275_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE0LD_0RC1RB_1LA---_0LA1LG_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE0RD_0LC1LB_1RA---_0RA1RG_1LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4275_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RB1LD_1LA0LG_0LF0RA_1RA---_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0LB1RD_1RA0RG_0RF0LA_1LA---_1RE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4275_03 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RD0LB_1RE1RD_1LA0RC_---1LG_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RB_1LD0RB_1LE1LD_1RA0LC_---1RG_1RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4275_04 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LB0LD_0LE1RB_0RF0LB_1RG0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1RB0RD_0RE1LB_0LF0RB_1LG0LE_0LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4275_05 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LG0LD_1RE0LE_1LA1RB_1LB0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1RG0RD_1LE0RE_1RA1LB_1RB0LG_0LD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4275_06 : ~halts (TM_from_str "1RB0LF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_1RA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_1LA0LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4275_07 : ~halts (TM_from_str "1RB0LF_1LC1RC_1LD0LB_1RE1LC_1RF0LF_1RG0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LC_1RD0RB_1LE1RC_1LF0RF_1LG0LE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4275_08 : ~halts (TM_from_str "1RB0LF_1LC1RD_---1LA_0RE0RE_1LB1RE_0LG0LC_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_---1RA_0LE0LE_1RB1LE_0RG0RC_1LE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4275_09 : ~halts (TM_from_str "1RB0LF_1LC1RG_0LF1LD_1RE0LA_0RB0RC_0RD1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_0RF1RD_1LE0RA_0LB0LC_0LD1RF_---0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4275_10 : ~halts (TM_from_str "1RB0LF_1RC0LF_0LD0LG_1LE1LD_0RF0LC_0RA1RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_0RD0RG_1RE1RD_0LF0RC_0LA1LF_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4275_11 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LC1RD_1RE---_1LA0RF_0RG0LA_0LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RC1LD_1LE---_1RA0LF_0LG0RA_0RE1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4275_12 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_1LE1LD_0LA0LC_1LE1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_1RE1RD_0RA0RC_1RE1RG_1RC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4275_13 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD1RA_1LE0LD_1LA1LG_1LB1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD1LA_1RE0RD_1RA1RG_1RB1RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4275_14 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LD0RE_1RG1LE_1LA1RC_1LB0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1RD0LE_1LG1RE_1RA1LC_1RB0RA_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4275_15 : ~halts (TM_from_str "1RB0LF_1RC1LB_0LD0LE_---0RE_1LF0RG_1LA1LC_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_0RD0RE_---0LE_1RF0LG_1RA1RC_1LE0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4275_16 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LD---_1LD0RE_1LF0LG_1LA0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0RD---_1RD0LE_1RF0RG_1RA0RA_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4275_17 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD1LE_0LF0RE_0LD1LC_1RG0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD1RE_0RF0LE_0RD1RC_1LG0RC_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4275_18 : ~halts (TM_from_str "1RB0LG_0LC0RD_---1RD_0RE1LA_1LF1LA_1LG1LB_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_---1LD_0LE1RA_1RF1RA_1RG1RB_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4275_19 : ~halts (TM_from_str "1RB0LG_0LC1LD_1RF1LD_0LE1LC_1RF0LF_1RA1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RD_1LF1RD_0RE1RC_1LF0RF_1LA1RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4275_20 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1LC_1LE0RC_1RB1LF_1LA0LG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD1RC_1RE0LC_1LB1RF_1RA0RG_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4275_21 : ~halts (TM_from_str "1RB0LG_0RC0LB_1RD1RE_1LB1LD_---0RF_1RA1RF_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RB_1LD1LE_1RB1RD_---0LF_1LA1LF_0RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4275_22 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RC_1LE1LA_1LA0LF_0LB---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0LC_1RE1RA_1RA0RF_0RB---_1RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4275_23 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD0RE_1LE1LF_1RC0LD_1LA0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LB_1LD0LE_1RE1RF_1LC0RD_1RA0LE_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4275_24 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD0RB_1LE---_1RF0RE_0LA1LB_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD0LB_1RE---_1LF0LE_0RA1RB_0LD1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
