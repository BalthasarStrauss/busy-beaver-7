(* CTL7D_092.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 92) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_00 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RA0LD_0RB0LE_0LA0LF_0LG1LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_1LA0RD_0LB0RE_0RA0RF_0RG1RC_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_01 : ~halts (TM_from_str "1RB0RC_1LC1RD_1RA0LD_1RE0LF_0RC0RA_0LA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_1LA0RD_1LE0RF_0LC0LA_0RA0RG_---1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_02 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LD1RD_1RG0LE_1LD0LF_0RB---_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_0RD1LD_1LG0RE_1RD0RF_0LB---_0LA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_03 : ~halts (TM_from_str "1RB0RC_1LC1RE_1LG1RD_0RC0LE_1LD1LF_0LD---_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_1RG1LD_0LC0RE_1RD1RF_0RD---_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_04 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RE0LD_1LC0LE_0LG1RF_1RG---_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_1LE0RD_1RC0RE_0RG1LF_1LG---_0LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_05 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RD0LC_1LE1LG_0RF0LE_1RA---_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LD0RC_1RE1RG_0LF0RE_1LA---_0RB1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_06 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RD0LC_1LE1LG_0RF0LE_1RA---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LD0RC_1RE1RG_0LF0RE_1LA---_1LA1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_07 : ~halts (TM_from_str "1RB0RC_1LC1RG_0LD1LD_0RE1LB_1RF1LC_1RA0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_0RD1RD_0LE1RB_1LF1RC_1LA0LA_---0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_092_08 : ~halts (TM_from_str "1RB0RC_1LC1RG_0RF0RD_1LG1LE_0LB0LE_1RA1LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_0LF0LD_1RG1RE_0RB0RE_1LA1RF_1RE---") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_09 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RD0LC_1LE1LF_0RF0LE_1RA1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1LD0RC_1RE1RF_0LF0RE_1LA1LF_1LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_10 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RF0LD_1LE1LD_1LC0LC_0RE0RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1LF0RD_1RE1RD_1RC0RC_0LE0LA_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_11 : ~halts (TM_from_str "1RB0RC_1RC---_1RD1RD_1RE1LD_1LF1RA_1LG0RF_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1LD1LD_1LE1RD_1RF1LA_1RG0LF_0RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_12 : ~halts (TM_from_str "1RB0RC_1RC0LG_1RD0RB_1LE0LA_---0LF_1LB1LF_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RG_1LD0LB_1RE0RA_---0RF_1RB1RF_1LB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_13 : ~halts (TM_from_str "1RB0RC_1RC0RE_0LD0LB_0RF0LE_1LF1LC_1RA1LG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LE_0RD0RB_0LF0RE_1RF1RC_1LA1RG_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_14 : ~halts (TM_from_str "1RB0RC_1RC0RE_1LD1RA_0LB1LB_0RG0LF_0LD---_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LE_1RD1LA_0RB1RB_0LG0RF_0RD---_0LF1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_15 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LC0LD_1RE0LE_1RA1LE_0LC1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_1RC0RD_1LE0RE_1LA1RE_0RC1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_16 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LC0LD_1RE0LE_1RA1LE_0RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_1RC0RD_1LE0RE_1LA1RE_0LA1LG_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_17 : ~halts (TM_from_str "1RB0RC_1RC1LA_1RD1RA_1LE1RF_1RB1LD_1RG0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RA_1LD1LA_1RE1LF_1LB1RD_1LG0RG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_18 : ~halts (TM_from_str "1RB0RC_1RC1LD_1LD1RE_1LB0LC_0RB1RF_0RA0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RD_1RD1LE_1RB0RC_0LB1LF_0LA0LG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_19 : ~halts (TM_from_str "1RB0RC_1RC1LD_1LD1RE_1LB0LC_0RB1RF_0RA1RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RD_1RD1LE_1RB0RC_0LB1LF_0LA1LG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_092_20 : ~halts (TM_from_str "1RB0RC_1RC1RA_1RD1RG_1LE0LD_1RA1LF_1RB1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LA_1LD1LG_1RE0RD_1LA1RF_1LB1RD_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_21 : ~halts (TM_from_str "1RB0RC_1RC1RE_0RD1RA_1LE0LA_1LF---_0LF0LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LE_0LD1LA_1RE0RA_1RF---_0RF0RG_0RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_22 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1RE_0LA1LD_0RA0LF_---1LG_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LE_1RD1LE_0RA1RD_0LA0RF_---1RG_0RE1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_23 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD1RE_0LA1LD_0RA0LF_---1LG_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LE_1RD1LE_0RA1RD_0LA0RF_---1RG_0RE1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_092_24 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LD0LA_0LF1LE_---0LC_1RG0LA_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LF_1RD0RA_0RF1RE_---0RC_1LG0RA_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
