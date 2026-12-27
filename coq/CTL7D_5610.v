(* CTL7D_5610.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5610) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5610_00 : ~halts (TM_from_str "1RB0LE_0RC1RG_0LD1RF_1LE1RE_1RD0LA_1LC0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_0RD1LF_1RE1LE_1LD0RA_1RC0LB_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5610_01 : ~halts (TM_from_str "1RB0LE_1LC0LF_1LA1RD_0RF1RC_0LA0LC_1LG0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RF_1RA1LD_0LF1LC_0RA0RC_1RG0LG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5610_02 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RD0LB_---1LE_1LF1RA_1RG1LG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_0LD0RB_---1RE_1RF1LA_1LG1RG_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5610_03 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RB1LD_0RB1LF_1RA---_1LG0LC_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LB1RD_0LB1RF_1LA---_1RG0RC_0RE1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5610_04 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RG0LD_1LA0LE_0LF0RA_0RC0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LG0RD_1RA0RE_0RF0LA_0LC0RD_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5610_05 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RE1LD_1RB0RD_1LF1RE_0LG0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_1LE1RD_1LB0LD_1RF1LE_0RG0RA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5610_06 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LA1LA_0RB1LA_1LF0LD_0LB1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_0RA1RA_0LB1RA_1RF0RD_0RB1RG_---0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5610_07 : ~halts (TM_from_str "1RB0LE_1LC1LG_0RD0LB_---0RE_1LF1RF_0RG0RD_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RG_0LD0RB_---0LE_1RF1LF_0LG0LD_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5610_08 : ~halts (TM_from_str "1RB0LE_1LC1LG_1RF1RD_0RC0LA_0RF1LE_1LA1RC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RG_1LF1LD_0LC0RA_0LF1RE_1RA1LC_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5610_09 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LG1LA_0RF0LC_0LD0LB_1RA0RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0RG1RA_0LF0RC_0RD0RB_1LA0LB_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5610_10 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LE_1LB1RG_0LA1LF_0RG1LG_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_0LD0RE_1RB1LG_0RA1RF_0LG1RG_0LE0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5610_11 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LB0RE_0LA1RE_1LF0RD_---1LG_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RD_1RB0LE_0RA1LE_1RF0LD_---1RG_1RB1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5610_12 : ~halts (TM_from_str "1RB0LE_1RC0LF_1LD0RF_1RF1LE_1LF1LC_1LG1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RF_1RD0LF_1LF1RE_1RF1RC_1RG1LA_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5610_13 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD---_1LE1LD_1LF1RE_0RB0LG_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD---_1RE1RD_1RF1LE_0LB0RG_0LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5610_14 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD1RE_1RE0RE_1LA0LE_0RG---_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_0LD1LE_1LE0LE_1RA0RE_0LG---_1RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5610_15 : ~halts (TM_from_str "1RB0LE_1RC1LC_1LD1RF_1RA0RB_0RF1LE_---1RG_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RC_1RD1LF_1LA0LB_0LF1RE_---1LG_0LC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5610_16 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0LF_0RE0LD_1RA0RG_---1LC_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0RF_0LE0RD_1LA0LG_---1RC_1RA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5610_17 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD0RB_1LB0RA_1LF1LD_1LG0LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD0LB_1RB0LA_1RF1RD_1RG0RA_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5610_18 : ~halts (TM_from_str "1RB0LE_1RC1RG_0LD1LC_1LF1LE_---0RC_0RB1LF_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0RD1RC_1RF1RE_---0LC_0LB1RF_1LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5610_19 : ~halts (TM_from_str "1RB0LE_1RC1RG_0RD1RD_1LE0RE_0LA1LF_0LB0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0LD1LD_1RE0LE_0RA1RF_0RB0RA_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5610_20 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LG0LD_0RE0LA_1LA0RE_1RG1LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LE_1RG0RD_0LE0RA_1RA0LE_1LG1RC_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5610_21 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1LC_1LE1RB_1LA0RA_1LG0LE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD1RC_1RE1LB_1RA0LA_1RG0RE_0RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5610_22 : ~halts (TM_from_str "1RB0LF_0RC0LA_1RD1RC_1LE0LB_---1LF_0RB1LG_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RA_1LD1LC_1RE0RB_---1RF_0LB1RG_0RD0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5610_23 : ~halts (TM_from_str "1RB0LF_0RC0LG_0LD1RA_1RE1LD_1RC1LF_1RC1LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RG_0RD1LA_1LE1RD_1LC1RF_1LC1RB_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5610_24 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD1RB_0LE0LG_0RB1LE_---1LD_0LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RD1LB_0RE0RG_0LB1RE_---1RD_0RF1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
