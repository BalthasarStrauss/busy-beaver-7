(* CTL7D_5059.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5059) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5059_00 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LA0LD_1RA0LG_0RF0RA_1RD1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RA0RD_1LA0RG_0LF0LA_1LD1RF_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5059_01 : ~halts (TM_from_str "1RB0LF_1LC1RG_1LA1LD_1LE1LC_0RA0LC_1RE1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_1RA1RD_1RE1RC_0LA0RC_1LE1RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5059_02 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0LD_0RE0RF_1LE0LA_1RA0LG_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0RD_0LE0LF_1RE0RA_1LA0RG_1LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5059_03 : ~halts (TM_from_str "1RB0LF_1RC0LB_1RD1LC_1RE0LB_0RF0RA_1LB0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RB_1LD1RC_1LE0RB_0LF0LA_1RB0LG_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5059_04 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD---_1LE1RA_0LG1LD_0RC0LE_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_1LD---_1RE1LA_0RG1RD_0LC0RE_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5059_05 : ~halts (TM_from_str "1RB0LF_1RC0LE_1RD0RG_1LE1RF_1RC1LD_1RB1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_1LD0LG_1RE1LF_1LC1RD_1LB1RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5059_06 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD0RA_1LA1LE_1LG1LC_0RC1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD0LA_1RA1RE_1RG1RC_0LC1RD_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5059_07 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD---_1RE1RA_1LA1RD_1LG0LA_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD---_1LE1LA_1RA1LD_1RG0RA_0RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5059_08 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RC_0LB0LE_1LA0LD_1LG0RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LC_0RB0RE_1RA0RD_1RG0LD_---0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5059_09 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RF_0LA0LE_0LA1LD_1RB0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LF_0RA0RE_0RA1RD_1LB0RG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5059_10 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RF_0LF0LE_0LA1LD_1RB0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LF_0RF0RE_0RA1RD_1LB0RG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5059_11 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0RE_0LE1RG_1RD1LF_1LA0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0LE_0RE1LG_1LD1RF_1RA0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5059_12 : ~halts (TM_from_str "1RB0LF_1RC0RC_1LC0RD_1RA1LE_0RA---_1LG0LD_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_1RC0LD_1LA1RE_0LA---_1RG0RD_1RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5059_13 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD0RB_1LB0LE_0LA0RF_1LC---_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD0LB_1RB0RE_0RA0LF_1RC---_1RF1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5059_14 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD1RA_0LE1LD_1RA1LA_---1LC_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD1LA_0RE1RD_1LA1RA_---1RC_0RA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5059_15 : ~halts (TM_from_str "1RB0LF_1RC1LF_1LD---_0RE1RD_1LF0RA_1LG0LB_1RG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RF_1RD---_0LE1LD_1RF0LA_1RG0RB_1LG1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5059_16 : ~halts (TM_from_str "1RB0LF_1RC1LG_1LD0RA_---1LE_1RA1RA_0RB0LG_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_1RD0LA_---1RE_1LA1LA_0LB0RG_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5059_17 : ~halts (TM_from_str "1RB0LF_1RC1RB_1RD0RG_1RE0RA_1LF1LF_1LA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_1LD0LG_1LE0LA_1RF1RF_1RA0RE_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5059_18 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LD1LC_1LG0RE_1LF1RB_1LA1LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0RD1RC_1RG0LE_1RF1LB_1RA1RC_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5059_19 : ~halts (TM_from_str "1RB0LF_1RC1RE_1LD0LG_0LA0RB_1LA0RB_0RC---_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1RD0RG_0RA0LB_1RA0LB_0LC---_1RE1RC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5059_20 : ~halts (TM_from_str "1RB0LF_1RC1RE_1RD---_1LE1LD_1RF0LD_1RG1RG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1LD---_1RE1RD_1LF0RD_1LG1LG_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5059_21 : ~halts (TM_from_str "1RB0LF_1RC1RF_1RD---_1RE0RG_1LA0RD_0LA1LE_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1LD---_1LE0LG_1RA0LD_0RA1RE_0RC1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5059_22 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD1RA_1LE1LC_0RA0LD_1RG1LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1LD1LA_1RE1RC_0LA0RD_1LG1RD_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5059_23 : ~halts (TM_from_str "1RB0LG_0LC---_1LE1RD_1RC1RF_0LF1LF_0RA0LE_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1RE1LD_1LC1LF_0RF1RF_0LA0RE_0RA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5059_24 : ~halts (TM_from_str "1RB0LG_0LC0LA_---1LD_1RE1LB_1RF0RD_1LG0RF_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RA_---1RD_1LE1RB_1LF0LD_1RG0LF_0RE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
