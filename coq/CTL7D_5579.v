(* CTL7D_5579.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5579) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5579_00 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1RE_1LF1LC_1RC0RE_0LG1LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1LE_1RF1RC_1LC0LE_0RG1RB_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5579_01 : ~halts (TM_from_str "1RB0LF_0RC0LB_0RD0LF_1RE---_1LA1RA_0RG1RF_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0LD0RF_1LE---_1RA1LA_0LG1LF_1RE0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5579_02 : ~halts (TM_from_str "1RB0LF_0RC0LD_1RD---_1RE1RC_1LF1RD_0RF0LG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RD_1LD---_1LE1LC_1RF1LD_0LF0RG_0RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5579_03 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1LA_0LE0RE_0RF0LC_0RG---_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1RA_0RE0LE_0LF0RC_0LG---_1RB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5579_04 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD1RE_1LC1RF_0RB1LF_1RD0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0RD1LE_1RC1LF_0LB1RF_1LD0RA_1LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5579_05 : ~halts (TM_from_str "1RB0LF_0RC1LB_1LD0LA_1LE---_0RA1LC_0RF1RG_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RB_1RD0RA_1RE---_0LA1RC_0LF1LG_1RE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5579_06 : ~halts (TM_from_str "1RB0LF_0RC1LE_1LD1RC_0RD1LB_0LA0LD_0RB0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1RD1LC_0LD1RB_0RA0RD_0LB0RG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5579_07 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD1LC_0LE0RF_1LA0LC_0RG1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RD1RC_0RE0LF_1RA0RC_0LG1RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5579_08 : ~halts (TM_from_str "1RB0LF_0RC1RA_1RD0LE_1RE0RF_1LC1LE_0RG1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1LD0RE_1LE0LF_1RC1RE_0LG1RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5579_09 : ~halts (TM_from_str "1RB0LF_1LB1RC_1LE0RD_1RC1LA_1LG1LF_0RA0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB1LC_1RE0LD_1LC1RA_1RG1RF_0LA0RE_---1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5579_10 : ~halts (TM_from_str "1RB0LF_1LC---_1LF0LD_1RE1LG_0RF0RC_0RG0RE_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1RF0RD_1LE1RG_0LF0LC_0LG0LE_1LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5579_11 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LG1LD_1RE---_1LA1RA_1LG0RD_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RG1RD_1LE---_1RA1LA_1RG0LD_0LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5579_12 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RE0LD_1LA1LG_1RD0LF_0LC0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1LE0RD_1RA1RG_1LD0RF_0RC0LA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5579_13 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LC1LA_0RB0RE_1RD0RD_0LA0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RC1RA_0LB0LE_1LD0LD_0RA0RG_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5579_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LA0LD_0RD1LA_1RA1RA_0RC1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RA0RD_0LD1RA_1LA1LA_0LC1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5579_15 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LG0LD_0RD1LA_1RA1RA_0LE0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RG0RD_0LD1RA_1LA1LA_0RE0LG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5579_16 : ~halts (TM_from_str "1RB0LF_1RC0LB_0RD1RG_0LE1RF_1LB0RC_0RE0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RB_0LD1LG_0RE1LF_1RB0LC_0LE0LE_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5579_17 : ~halts (TM_from_str "1RB0LF_1RC0LB_0RD1RG_0LE1RF_1LB0RC_1LD0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RB_0LD1LG_0RE1LF_1RB0LC_1RD0LE_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5579_18 : ~halts (TM_from_str "1RB0LF_1RC0RB_0LD0RA_1LE1LD_0LA0LG_0RC---_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_0RD0LA_1RE1RD_0RA0RG_0LC---_0RA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5579_19 : ~halts (TM_from_str "1RB0LF_1RC1LG_1LD0RA_0RB1LE_0RC1LF_1RB0LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_1RD0LA_0LB1RE_0LC1RF_1LB0RD_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5579_20 : ~halts (TM_from_str "1RB0LG_0LC0RD_0RD1LA_1RE1RD_1RF0LC_1LC---_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_0LD1RA_1LE1LD_1LF0RC_1RC---_0LF0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5579_21 : ~halts (TM_from_str "1RB0LG_0LC1RE_1LG1LD_0RB1LF_1RA1RD_---0RC_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LE_1RG1RD_0LB1RF_1LA1LD_---0LC_0LB0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5579_22 : ~halts (TM_from_str "1RB0LG_0RC0RF_0RD0RB_0RE0RG_1LF---_0LF1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_0LD0LB_0LE0LG_1RF---_0RF1LA_1RG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5579_23 : ~halts (TM_from_str "1RB0LG_0RC1LF_1RD1RC_1RE0RC_1LB---_1LD0LA_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_1LD1LC_1LE0LC_1RB---_1RD0RA_0LD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5579_24 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD1LC_0LE0RA_0LF0LC_1RC---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD1RC_0RE0LA_0RF0RC_1LC---_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
