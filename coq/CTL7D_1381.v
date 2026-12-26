(* CTL7D_1381.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1381) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1381_00 : ~halts (TM_from_str "1RB0LA_1RC0RA_0RD0RG_0LE1RA_1LF1LF_1RC0LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_0LD0LG_0RE1LA_1RF1RF_1LC0RF_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1381_01 : ~halts (TM_from_str "1RB0LA_1RC0RF_0RD1LE_1LE1RG_0LF0LE_0RA1LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_0LD1RE_1RE1LG_0RF0RE_0LA1RA_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1381_02 : ~halts (TM_from_str "1RB0LA_1RC1LD_1RD1LE_1LC0RF_0RB0LC_1RG1RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RD_1LD1RE_1RC0LF_0LB0RC_1LG1LA_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1381_03 : ~halts (TM_from_str "1RB0LA_1RC1LF_1LD0RD_1RG1LE_1RG0RB_0LB0RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RF_1RD0LD_1LG1RE_1LG0LB_0RB0LB_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1381_04 : ~halts (TM_from_str "1RB0LA_1RC1LG_1LD0RD_1RF1LE_1RF0LB_---0RA_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RG_1RD0LD_1LF1RE_1LF0RB_---0LA_1LD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1381_05 : ~halts (TM_from_str "1RB0LA_1RC1RB_0RD0RF_1LE0RG_0LE1LA_1RE1RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LB_0LD0LF_1RE0LG_0RE1RA_1LE1LC_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1381_06 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1RG_1LF1LE_---1LD_0LG0LF_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1LG_1RF1RE_---1RD_0RG0RF_0LA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1381_07 : ~halts (TM_from_str "1RB0LB_0LC0LF_---1LD_1LE1LA_0RD1RC_1RG1LF_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RF_---1RD_1RE1RA_0LD1LC_1LG1RF_0RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1381_08 : ~halts (TM_from_str "1RB0LB_0LC0RA_1RD1LB_0RE---_1RF1RD_0LF1RG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LA_1LD1RB_0LE---_1LF1LD_0RF1LG_1RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1381_09 : ~halts (TM_from_str "1RB0LB_0LC0RG_1LF1LD_0LE0LC_1LB---_1LG0RA_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_1RF1RD_0RE0RC_1RB---_1RG0LA_1LA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1381_10 : ~halts (TM_from_str "1RB0LB_0RC---_1LD0RF_1LE0LE_0LA1LD_0LG1RF_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC---_1RD0LF_1RE0RE_0RA1RD_0RG1LF_1LD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1381_11 : ~halts (TM_from_str "1RB0LB_0RC0LA_1RD---_1RE0LC_1RF0RE_1LG0RD_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RA_1LD---_1LE0RC_1LF0LE_1RG0LD_0RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1381_12 : ~halts (TM_from_str "1RB0LB_0RC1LA_1LD0LE_0LA---_1RE0RF_1RG0RD_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RA_1RD0RE_0RA---_1LE0LF_1LG0LD_0RF0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1381_13 : ~halts (TM_from_str "1RB0LB_0RC1LE_1LD1RG_1LB0LE_0RF1LA_---0LC_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RE_1RD1LG_1RB0RE_0LF1RA_---0RC_1LD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1381_14 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RB_1LE0LA_1LA0LF_1RC1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD1LB_1RE0RA_1RA0RF_1LC1RC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1381_15 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RB_1LE1RF_0LF0LF_1RC1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD1LB_1RE1LF_0RF0RF_1LC1RC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1381_16 : ~halts (TM_from_str "1RB0LB_0RC1RB_1RD1RA_1LE0LD_0LA1LF_0LG1LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LB_1LD1LA_1RE0RD_0RA1RF_0RG1RE_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1381_17 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LC1LD_1LE---_0RF0LG_---1RG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1RC1RD_1RE---_0LF0RG_---1LG_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1381_18 : ~halts (TM_from_str "1RB0LB_1LC0RC_1LD1LB_0LE0LE_1LA1RF_0RG0RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LC_1RD1RB_0RE0RE_1RA1LF_0LG0LE_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1381_19 : ~halts (TM_from_str "1RB0LB_1LC0RC_1RD0LD_1RE0LC_1RF0LE_1RA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LC_1LD0RD_1LE0RC_1LF0RE_1LA1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1381_20 : ~halts (TM_from_str "1RB0LB_1LC0RF_0RE0LD_1LE0RG_1LA0LE_1RB0RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_0LE0RD_1RE0LG_1RA0RE_1LB0LC_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1381_21 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RF0RD_1RG0LE_1LB---_1RE1RC_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_1LF0LD_1LG0RE_1RB---_1LE1LC_1RA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1381_22 : ~halts (TM_from_str "1RB0LB_1LC1LA_0RD1LB_0LE1RE_1RG0RF_1LB1RD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_0LD1RB_0RE1LE_1LG0LF_1RB1LD_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1381_23 : ~halts (TM_from_str "1RB0LB_1LC1LA_1RC0LD_1RD1RE_1LF0RG_1RD0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_1LC0RD_1LD1LE_1RF0LG_1LD0RA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1381_24 : ~halts (TM_from_str "1RB0LB_1LC1LE_---1LD_1LA0LA_1RG1RF_1LB0RE_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RE_---1RD_1RA0RA_1LG1LF_1RB0LE_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
