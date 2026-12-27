(* CTL7D_3274.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3274) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3274_00 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LA0RF_0RA0LE_1LD1RF_1RA0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LD_1RA0LF_0LA0RE_1RD1LF_1LA0LG_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3274_01 : ~halts (TM_from_str "1RB1LB_1RC0RF_0LD0LC_1RE1LD_1RA1LC_0RG0RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LF_0RD0RC_1LE1RD_1LA1RC_0LG0LC_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3274_02 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD1RA_1LE0LD_1LF0LG_1RA0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LF_1RD1LA_1RE0RD_1RF0RG_1LA0RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3274_03 : ~halts (TM_from_str "1RB1LB_1RC1RG_1LD0RB_1RF1LE_1LD0LD_0RD0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LG_1RD0LB_1LF1RE_1RD0RD_0LD0RA_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3274_04 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LA_1RE0LC_1LD1RF_1RF1RG_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RA_1LE0RC_1RD1LF_1LF1LG_0LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3274_05 : ~halts (TM_from_str "1RB1LC_0LA0RG_1LD0LF_1RE0LC_0LF0RD_0RB0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LG_1RD0RF_1LE0RC_0RF0LD_0LB0LA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3274_06 : ~halts (TM_from_str "1RB1LC_0LA1LA_0LD0RB_1RE0LE_0RF1LG_1LA0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RA_0RD0LB_1LE0RE_0LF1RG_1RA0LC_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3274_07 : ~halts (TM_from_str "1RB1LC_0LA1LD_1LA0LA_1LD0RE_---1RF_0RG1RD_1LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RD_1RA0RA_1RD0LE_---1LF_0LG1LD_1RG1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3274_08 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RE1LE_---1RF_1LA1RG_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LE1RE_---1LF_1RA1LG_0LB1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3274_09 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RF1RE_0RB1RE_---1RG_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LF1LE_0LB1LE_---1LG_1RF1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3274_10 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0RF_0RG1RE_0RB1RE_0RA1LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0LF_0LG1LE_0LB1LE_0LA1RB_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3274_11 : ~halts (TM_from_str "1RB1LC_0LA1RE_1LD0RF_1RB1LG_1LF0RB_1RC0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_1RD0LF_1LB1RG_1RF0LB_1LC0RE_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3274_12 : ~halts (TM_from_str "1RB1LC_0LA1RE_1RA1LD_0LC1LC_0RB1RF_1RC0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_1LA1RD_0RC1RC_0LB1LF_1LC0LG_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3274_13 : ~halts (TM_from_str "1RB1LC_0LC0RD_0LA1LA_1RE1RC_0LA1RF_0RG0LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_0RA1RA_1LE1LC_0RA1LF_0LG0RB_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3274_14 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LF1LD_0LE0LG_1LA1RE_1LA0LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LE_0RF1RD_0RE0RG_1RA1LE_1RA0RF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3274_15 : ~halts (TM_from_str "1RB1LC_0LC0RE_1RD0LD_1LA0LG_0RF---_1RA0RA_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LE_1LD0RD_1RA0RG_0LF---_1LA0LA_1RB1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3274_16 : ~halts (TM_from_str "1RB1LC_0LC1LA_0LD1LC_1RE0LE_0RF1LG_1LA0RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RA_0RD1RC_1LE0RE_0LF1RG_1RA0LC_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3274_17 : ~halts (TM_from_str "1RB1LC_0LC1LC_0LD1LC_1RE0LE_0RF1LG_1LA0RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RC_0RD1RC_1LE0RE_0LF1RG_1RA0LC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3274_18 : ~halts (TM_from_str "1RB1LC_0LC1RG_---1LD_1RE0LE_1LA0LF_1RE1RA_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LG_---1RD_1LE0RE_1RA0RF_1LE1LA_0LF1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3274_19 : ~halts (TM_from_str "1RB1LC_0RC---_1LD0RG_0LE1LG_0LG0LF_1LC0RF_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1RD0LG_0RE1RG_0RG0RF_1RC0LF_1LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3274_20 : ~halts (TM_from_str "1RB1LC_0RC---_1LD1RF_1LE0LE_1RF0LD_0RC0RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1RD1LF_1RE0RE_1LF0RD_0LC0LG_1LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3274_21 : ~halts (TM_from_str "1RB1LC_0RC0RC_1RD1LE_1RE1RC_0LF0LG_1RE1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LC_1LD1RE_1LE1LC_0RF0RG_1LE1RF_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3274_22 : ~halts (TM_from_str "1RB1LC_0RC1LD_0LD1RG_0LE0RC_0LF1LD_1RG1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RD_0RD1LG_0RE0LC_0RF1RD_1LG1RG_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3274_23 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0LG_1LA0LD_1RE0RF_0RC1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0RG_1RA0RD_1LE0LF_0LC1LF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3274_24 : ~halts (TM_from_str "1RB1LC_0RC1RG_1RD0RA_0RE1LF_1RF---_1LA0LD_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LG_1LD0LA_0LE1RF_1LF---_1RA0RD_1RG1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
