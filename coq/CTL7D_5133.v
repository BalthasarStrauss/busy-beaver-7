(* CTL7D_5133.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5133) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5133_00 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RE1RB_0LE1RC_1RF0LG_0RB---_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1LE1LB_0RE1LC_1LF0RG_0LB---_1RA1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5133_01 : ~halts (TM_from_str "1RB0LG_1LC1RB_1RA0LD_1LE0RF_0LC0LA_1RD1RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_1LA0RD_1RE0LF_0RC0RA_1LD1LB_1RF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5133_02 : ~halts (TM_from_str "1RB0LG_1LC1RB_1RA0LD_1LE0RF_0LC0LA_1RD1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_1LA0RD_1RE0LF_0RC0RA_1LD1LB_1LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5133_03 : ~halts (TM_from_str "1RB0LG_1LC1RE_0LD1LD_1LA0LF_0RB1RE_0RE0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_0RD1RD_1RA0RF_0LB1LE_0LE0RA_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5133_04 : ~halts (TM_from_str "1RB0LG_1RC0RF_0RD---_1LE0RG_1RF0LA_0LE1LF_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_0LD---_1RE0LG_1LF0RA_0RE1RF_0LD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5133_05 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0LA_1RB0LE_1RD1LC_0RD0LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0RA_1LB0RE_1LD1RC_0LD0RC_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5133_06 : ~halts (TM_from_str "1RB0RA_0LC0RC_1LG1LD_1RE0LC_0RA1RF_1RA---_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LC_1RG1RD_1LE0RC_0LA1LF_1LA---_0RD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5133_07 : ~halts (TM_from_str "1RB0RA_0LC1LB_1LF0LD_0RE1RC_1LD1RF_1RA1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RB_1RF0RD_0LE1LC_1RD1LF_1LA1RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5133_08 : ~halts (TM_from_str "1RB0RA_0LC1LB_1LF1LD_0RD1RE_1RA0RB_1RA1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RB_1RF1RD_0LD1LE_1LA0LB_1LA1RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5133_09 : ~halts (TM_from_str "1RB0RA_0LC1LB_1LF1LD_0RE1LG_0LB1RF_1RA1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RB_1RF1RD_0LE1RG_0RB1LF_1LA1RG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5133_10 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1RE0LF_0LF1RC_1RG1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RA0RD_1LE0RF_0RF1LC_1LG1RE_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5133_11 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1LG_1RA0RE_1LG0LF_0RE---_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LC_1RD1RG_1LA0LE_1RG0RF_0LE---_0RC1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5133_12 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1LG_1RA0RE_1LG1LF_0RC---_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LC_1RD1RG_1LA0LE_1RG1RF_0LC---_0RC1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5133_13 : ~halts (TM_from_str "1RB0RB_0LC1RD_1RE1LA_0RB1RF_1LF0LA_0RG0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LD_1LE1RA_0LB1LF_1RF0RA_0LG0RE_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5133_14 : ~halts (TM_from_str "1RB0RB_0LC1RF_1LD1LC_0LE0LG_1LA---_1RA0RG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LF_1RD1RC_0RE0RG_1RA---_1LA0LG_1LB0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5133_15 : ~halts (TM_from_str "1RB0RB_0RC0RD_1LA0LF_1RE0RA_1LF0RG_0LC0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LD_1RA0RF_1LE0LA_1RF0LG_0RC0RE_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5133_16 : ~halts (TM_from_str "1RB0RB_0RC1LF_0LD1LD_1RE1LA_1LC0RF_0RG1RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_0RD1RD_1LE1RA_1RC0LF_0LG1LA_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5133_17 : ~halts (TM_from_str "1RB0RB_1LC0RD_0LA1LD_1RC1LE_0RF0LC_---1RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_0RA1RD_1LC1RE_0LF0RC_---1LG_0LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5133_18 : ~halts (TM_from_str "1RB0RB_1LC0RE_1LE0LD_0LE0RB_0LF0LB_0RG1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_1RE0RD_0RE0LB_0RF0RB_0LG1RG_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5133_19 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LE0LD_0LC0LG_0RF0LB_0RB1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1RE0RD_0RC0RG_0LF0RB_0LB1RA_0RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5133_20 : ~halts (TM_from_str "1RB0RC_0LC1RE_0RA1RD_1LE0LF_1LB1LD_0LG1RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LE_0LA1LD_1RE0RF_1RB1RD_0RG1LC_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5133_21 : ~halts (TM_from_str "1RB0RC_1LB0RA_1LD1RA_0LE---_1LF1LD_0LA0LG_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0LA_1RD1LA_0RE---_1RF1RD_0RA0RG_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5133_22 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RF1LD_0RB1LG_1RD0LE_---1RA_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_1LF1RD_0LB1RG_1LD0RE_---1LA_1RB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5133_23 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RF0LD_1LE1LG_1LA1LB_1LC1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LF0RD_1RE1RG_1RA1RB_1RC1LA_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5133_24 : ~halts (TM_from_str "1RB0RC_1LC0RD_0LF1LA_1RG1RE_1LF0RF_1RB1LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LD_0RF1RA_1LG1LE_1RF0LF_1LB1RC_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
