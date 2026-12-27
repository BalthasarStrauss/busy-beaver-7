(* CTL7D_5371.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5371) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5371_00 : ~halts (TM_from_str "1RB0LC_1LC1RG_1RD0LB_1LA0RE_1RF---_0RG1RC_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_1LD0RB_1RA0LE_1LF---_0LG1LC_0LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5371_01 : ~halts (TM_from_str "1RB0LC_1RC0LE_1LA0RD_0LE1RB_0RB0LF_1RA1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RE_1RA0LD_0RE1LB_0LB0RF_1LA1RG_1RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5371_02 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LD0RG_1LE0LA_0LF1LD_0RA---_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RG_1RD0LG_1RE0RA_0RF1RD_0LA---_1LB1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5371_03 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LD0RG_1LE0LA_1LF1LD_1RA---_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RG_1RD0LG_1RE0RA_1RF1RD_1LA---_1LB1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5371_04 : ~halts (TM_from_str "1RB0LC_1RC1RE_0RD0LD_1LA0LA_0RF0RC_1RG---_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_0LD0RD_1RA0RA_0LF0LC_1LG---_1LD0LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5371_05 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1LE_1RF1LC_0LC1RD_---0RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1RE_1LF1RC_0RC1LD_---0LG_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5371_06 : ~halts (TM_from_str "1RB0LD_0RC0LF_1LD0LA_0LE---_0RB1LE_1RG0RA_1RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RF_1RD0RA_0RE---_0LB1RE_1LG0LA_1LF1LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5371_07 : ~halts (TM_from_str "1RB0LD_0RC0LF_1RD1RF_1LE1LE_1LA1LE_---1RG_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RF_1LD1LF_1RE1RE_1RA1RE_---1LG_1LB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5371_08 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD0LB_1LE0RG_0RC1LA_---0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD0RB_1RE0LG_0LC1RA_---0LG_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5371_09 : ~halts (TM_from_str "1RB0LD_0RC1RB_1RD0RF_1LE0LG_1LA1LE_---0RD_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1LD0LF_1RE0RG_1RA1RE_---0LD_1LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5371_10 : ~halts (TM_from_str "1RB0LD_0RC1RD_1RD0RG_0LE0LF_0RA1LD_1LE0RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LD_1LD0LG_0RE0RF_0LA1RD_1RE0LD_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5371_11 : ~halts (TM_from_str "1RB0LD_0RC1RG_1LD---_1RE0LB_0LF0RF_1LA0LA_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LG_1RD---_1LE0RB_0RF0LF_1RA0RA_0LE1LA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5371_12 : ~halts (TM_from_str "1RB0LD_1LC1LE_0LA1RA_0RB1RD_1RF0RG_0LG1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RE_0RA1LA_0LB1LD_1LF0LG_0RG1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5371_13 : ~halts (TM_from_str "1RB0LD_1LC1RB_0LA1LD_1LA1RE_0RF0RD_1LC1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0RA1RD_1RA1LE_0LF0LD_1RC1LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5371_14 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RA1LB_1RD0LB_0RF1LD_0RG1RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_0LA1RB_1LD0RB_0LF1RD_0LG1LC_---1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5371_15 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RE_1LA0RB_1LF1RB_1RA1LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0LE_1RA0LB_1RF1LB_1LA1RD_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5371_16 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RB_1LE1LC_1LF0LC_0LG0LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LB_1RE1RC_1RF0RC_0RG0RE_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5371_17 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RB_1LF1LE_1LA---_1LG0LC_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LB_1RF1RE_1RA---_1RG0RC_0LF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5371_18 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RB_1LE0LD_0LF0LC_1LA1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LB_1RE0RD_0RF0RC_1RA1RG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5371_19 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RB_1LE0LD_0LF0LC_1LG1RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LB_1RE0RD_0RF0RC_1RG1LC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5371_20 : ~halts (TM_from_str "1RB0LD_1RC0RC_1LA0RG_0LF0LE_1RC0LD_0LC0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LC_1RA0LG_0RF0RE_1LC0RD_0RC0LA_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5371_21 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LD0RG_0LF0LE_0RA0LC_1RE1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LD_1RD0LG_0RF0RE_0LA0RC_1LE1LG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5371_22 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LA1RF_1RA1LA_1LC---_0RG1LF_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_0RA1LF_1LA1RA_1RC---_0LG1RF_0LB1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5371_23 : ~halts (TM_from_str "1RB0LD_1RC0RE_0RD0RF_1LE---_1LF0LC_0LG0RA_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_0LD0LF_1RE---_1RF0RC_0RG0LA_0LB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5371_24 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD0LB_1RE0LC_0RA0LF_---1LG_1LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD0RB_1LE0RC_0LA0RF_---1RG_1RE1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
