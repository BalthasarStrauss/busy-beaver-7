(* CTL7D_5222.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5222) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5222_00 : ~halts (TM_from_str "1RB1LC_0RC1RA_1RD0LG_1LE0RB_1RA1LF_1LD0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LA_1LD0RG_1RE0LB_1LA1RF_1RD0RE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5222_01 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LC1LD_1LE1LA_1RF1RG_1LG0RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LE_1RC1RD_1RE1RA_1LF1LG_1RG0LE_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5222_02 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0LA_1LE0LF_1LA1RA_---0RG_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0RA_1RE0RF_1RA1LA_---0LG_0LE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5222_03 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LD0LA_1RE1LF_1RB1RB_0RG0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_0RD0RA_1LE1RF_1LB1LB_0LG0RG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5222_04 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LA0LG_0RF1RE_---1RD_1RG0RC_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RA0RG_0LF1LE_---1LD_1LG0LC_1RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5222_05 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RC1LD_1LE1LA_1RG1RF_---0LD_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1LC1RD_1RE1RA_1LG1LF_---0RD_1RF0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5222_06 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LA1LD_1RB1RB_1RG1RF_1LA0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_0RA1RD_1LB1LB_1LG1LF_1RA0LA_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5222_07 : ~halts (TM_from_str "1RB1LC_1LC1LA_0LA1RD_1RG1RE_1LF0RF_1LG0RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RA_0RA1LD_1LG1LE_1RF0LF_1RG0LC_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5222_08 : ~halts (TM_from_str "1RB1LC_1LC1RC_1RG0LD_1LE1LC_0LF0LE_0RA1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LC_1LG0RD_1RE1RC_0RF0RE_0LA1LB_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5222_09 : ~halts (TM_from_str "1RB1LC_1RC0RF_1RD0LE_0LE1RC_1RA1LE_0RG0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1LD0RE_0RE1LC_1LA1RE_0LG0LA_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5222_10 : ~halts (TM_from_str "1RB1LC_1RC1LA_1RD1RF_1LE0LD_0RC0RB_1RG0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RA_1LD1LF_1RE0RD_0LC0LB_1LG0RA_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5222_11 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LC1LD_1LE1LA_1RG1RF_---0LD_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RC1RD_1RE1RA_1LG1LF_---0RD_1RF0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5222_12 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LA0LD_0RE1LA_1LB---_0RG0RD_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RA0RD_0LE1RA_1RB---_0LG0LD_1LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5222_13 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RA1LA_1LB0LE_0LF---_0LG0LD_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LB_1LA1RA_1RB0RE_0RF---_0RG0RD_0LC1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5222_14 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RA1LA_1LB0LE_0LF0RB_0RB0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LB_1LA1RA_1RB0RE_0RF0LB_0LB0RG_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5222_15 : ~halts (TM_from_str "1RB1LD_0LC0RB_1RA1LA_1LB0LE_0LF0RE_1RA0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LB_1LA1RA_1RB0RE_0RF0LE_1LA0RG_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5222_16 : ~halts (TM_from_str "1RB1LD_0LC0RG_0RA0LD_1LE---_0LF1RB_1LA0LD_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LG_0LA0RD_1RE---_0RF1LB_1RA0RD_1RD0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5222_17 : ~halts (TM_from_str "1RB1LD_0RC1RA_0LD1RG_1LE0LA_1RF1LE_---1RB_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LA_0RD1LG_1RE0RA_1LF1RE_---1LB_0LE0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5222_18 : ~halts (TM_from_str "1RB1LD_0RC1RG_1RD0LF_1LE0RA_---0LA_1LC1LF_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LG_1LD0RF_1RE0LA_---0RA_1RC1RF_0RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5222_19 : ~halts (TM_from_str "1RB1LD_1LC---_0LD1LC_1RE1LE_1RF0LG_1RA0RD_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_0RD1RC_1LE1RE_1LF0RG_1LA0LD_0LC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5222_20 : ~halts (TM_from_str "1RB1LD_1LC0LB_1LE0RA_0RE---_0RF0LB_1RC1RG_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RB_1RE0LA_0LE---_0LF0RB_1LC1LG_0LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5222_21 : ~halts (TM_from_str "1RB1LD_1LC0LG_1RA1LB_0RF1RE_---1RD_1RG0RB_1LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RG_1LA1RB_0LF1LE_---1LD_1LG0LB_1RC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5222_22 : ~halts (TM_from_str "1RB1LD_1LC0RD_1LF0RB_1RE0LG_0RB0LF_0LA0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LD_1RF0LB_1LE0RG_0LB0RF_0RA0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5222_23 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RE0LD_0LC---_1LF0LB_1LE1LA_1RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_1LE0RD_0RC---_1RF0RB_1RE1RA_1LF0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5222_24 : ~halts (TM_from_str "1RB1LD_1LC1LA_1RF0RA_0LE1RE_1LB0LB_---0RG_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RA_1LF0LA_0RE1LE_1RB0RB_---0LG_1LE0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
