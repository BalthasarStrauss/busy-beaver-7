(* CTL7D_565.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 565) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_565_00 : ~halts (TM_from_str "1RB0RC_1LC---_0RD1LD_1RA1RE_0RG1LF_0LA1LE_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_0LD1RD_1LA1LE_0LG1RF_0RA1RE_0RC0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_565_01 : ~halts (TM_from_str "1RB0RC_1LC---_0RD1RC_1LE0LF_1LF0LD_1RG1LE_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_0LD1LC_1RE0RF_1RF0RD_1LG1RE_1RG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_565_02 : ~halts (TM_from_str "1RB0RC_1LC---_0RG0LD_0RD1LE_1LF0LB_0RE0LE_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_0LG0RD_0LD1RE_1RF0RB_0LE0RE_1LA1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_565_03 : ~halts (TM_from_str "1RB0RC_1LC---_0RG0LD_0RD1LE_1LF1LC_1RF0LE_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_0LG0RD_0LD1RE_1RF1RC_1LF0RE_1LA1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_565_04 : ~halts (TM_from_str "1RB0RC_1LC---_0RG1LD_1RC0LE_0LF0RE_0LD1RA_1RG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_0LG1RD_1LC0RE_0RF0LE_0RD1LA_1LG1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_565_05 : ~halts (TM_from_str "1RB0RC_1LC---_1LF0RD_0LG0RE_1LC1LG_0LD1LB_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1RF0LD_0RG0LE_1RC1RG_0RD1RB_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_565_06 : ~halts (TM_from_str "1RB0RC_1LC---_1RA1LD_0LE0LG_0RF1LD_1RF1RC_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1LA1RD_0RE0RG_0LF1RD_1LF1LC_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_565_07 : ~halts (TM_from_str "1RB0RC_1LC---_1RA1RD_1RC1LE_1LG0LF_0RF0LG_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1LA1LD_1LC1RE_1RG0RF_0LF0RG_1RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_565_08 : ~halts (TM_from_str "1RB0RC_1LC---_1RD1RD_1RE1LD_1LF1RA_1LG0RF_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1LD1LD_1LE1RD_1RF1LA_1RG0LF_0RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_565_09 : ~halts (TM_from_str "1RB0RC_1LC0LA_1LD0LB_1RE1LC_0RG1RF_0LG0RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RA_1RD0RB_1LE1RC_0LG1LF_0RG0LE_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_565_10 : ~halts (TM_from_str "1RB0RC_1LC0LA_1LD0LB_1RE1LC_0RG1RF_1LD0RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RA_1RD0RB_1LE1RC_0LG1LF_1RD0LE_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_565_11 : ~halts (TM_from_str "1RB0RC_1LC0LA_1LE1LD_0LE---_0RF0LB_1RA1RG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RA_1RE1RD_0RE---_0LF0RB_1LA1LG_0LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_565_12 : ~halts (TM_from_str "1RB0RC_1LC0LA_1RA0LD_0RB1LE_1LD0LF_0RE0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RA_1LA0RD_0LB1RE_1RD0RF_0LE0RG_---0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_565_13 : ~halts (TM_from_str "1RB0RC_1LC0LA_1RA0RD_1RE1LE_1LF0RA_0LB0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RA_1LA0LD_1LE1RE_1RF0LA_0RB0RG_0RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_565_14 : ~halts (TM_from_str "1RB0RC_1LC0LA_1RD1LC_1LA1RE_1RG1LF_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RA_1LD1RC_1RA1LE_1LG1RF_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_565_15 : ~halts (TM_from_str "1RB0RC_1LC0LB_0RE0LD_1LA1LG_1RA0RF_1RE---_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RB_0LE0RD_1RA1RG_1LA0LF_1LE---_1RA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_565_16 : ~halts (TM_from_str "1RB0RC_1LC0LB_1LE0RD_1RA1LD_1LF0LG_0LA0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RB_1RE0LD_1LA1RD_1RF0RG_0RA0RE_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_565_17 : ~halts (TM_from_str "1RB0RC_1LC0LB_1RD0LB_1RE0RE_1RA1RF_0LF0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RB_1LD0RB_1LE0LE_1LA1LF_0RF0LG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_565_18 : ~halts (TM_from_str "1RB0RC_1LC0LB_1RE1LD_0LE0LF_1LA0LF_---0LG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RB_1LE1RD_0RE0RF_1RA0RF_---0RG_1LG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_565_19 : ~halts (TM_from_str "1RB0RC_1LC0LB_1RE1LD_1RA1RF_0RD1RE_---1RG_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RB_1LE1RD_1LA1LF_0LD1LE_---1LG_1RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_565_20 : ~halts (TM_from_str "1RB0RC_1LC0LC_0RD1LD_1RA0LE_1LA1LF_0RA0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RC_0LD1RD_1LA0RE_1RA1RF_0LA0RG_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_565_21 : ~halts (TM_from_str "1RB0RC_1LC0LC_1LD0LB_0RE0RC_0RF1RF_1RG1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RC_1RD0RB_0LE0LC_0LF1LF_1LG1LE_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_565_22 : ~halts (TM_from_str "1RB0RC_1LC0LC_1RD0LD_1RE0LF_1LB0RA_0RA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RC_1LD0RD_1LE0RF_1RB0LA_0LA0LG_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_565_23 : ~halts (TM_from_str "1RB0RC_1LC0LC_1RE0LD_0RE1LB_1RF1RA_0LE1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RC_1LE0RD_0LE1RB_1LF1LA_0RE1LG_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_565_24 : ~halts (TM_from_str "1RB0RC_1LC0LC_1RE0LD_0RE1LB_1RF1RA_1RB1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RC_1LE0RD_0LE1RB_1LF1LA_1LB1LG_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
