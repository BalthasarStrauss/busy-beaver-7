(* CTL7D_6595.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6595) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6595_00 : ~halts (TM_from_str "1RB1LE_1LC---_0RF1RD_0RG0LA_1LC0LB_0LG1RC_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_0LF1LD_0LG0RA_1RC0RB_0RG1LC_1RE0LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6595_01 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LB1RA_1RE0LA_1LF0RB_---0LG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_1RB1LA_1LE0RA_1RF0LB_---0RG_1RB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6595_02 : ~halts (TM_from_str "1RB1LE_1RC1RE_1RD1LF_1LA0LB_1RG0LC_1LC0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LE_1LD1RF_1RA0RB_1LG0RC_1RC0LE_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6595_03 : ~halts (TM_from_str "1RB1LF_0RC0LA_1LD0RD_1LE---_0RG1RB_1LE0LF_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RA_1RD0LD_1RE---_0LG1LB_1RE0RF_1RA1LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6595_04 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD1RE_0RE---_1RF0LB_0LG1RB_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD1LE_0LE---_1LF0RB_0RG1LB_0LA1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6595_05 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RD0LC_1LE0RB_0RA0LF_1RF1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1LD0RC_1RE0LB_0LA0RF_1LF1RG_---0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6595_06 : ~halts (TM_from_str "1RB1LG_0LB1RC_0LD0LA_1LF0RE_1LC0RD_1RE0LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB1LC_0RD0RA_1RF0LE_1RC0LD_1LE0RF_---0RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6595_07 : ~halts (TM_from_str "1RB1LG_0LC1LE_1LF0RD_1LE0RC_0LC0LA_1RD0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RE_1RF0LD_1RE0LC_0RC0RA_1LD0RF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6595_08 : ~halts (TM_from_str "1RB1LG_0RC0RA_0RD0RC_1RE0LE_1LE1RF_---1LB_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_0LD0LC_1LE0RE_1RE1LF_---1RB_0RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6595_09 : ~halts (TM_from_str "1RB1LG_1LC0RF_---0LD_1LE0RF_1RF0LE_0LA0RD_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_---0RD_1RE0LF_1LF0RE_0RA0LD_1LB0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6595_10 : ~halts (TM_from_str "1RB1LG_1LC1RA_1LF0RD_0RB0LE_1LD0RC_0LA---_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_1RF0LD_0LB0RE_1RD0LC_0RA---_0RD1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6595_11 : ~halts (TM_from_str "1RB1RA_0RC0RF_1RD---_1LE1LD_0RA0LD_1RG0LE_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LF_1LD---_1RE1RD_0LA0RD_1LG0RE_0RD1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6595_12 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA1LD_0LE0RC_1LB0LC_1RG0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0LA1RD_0RE0LC_1RB0RC_1LG0LE_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6595_13 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA1LD_1RC0LE_1LB0LC_0RG0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0LA1RD_1LC0RE_1RB0RC_0LG0LE_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6595_14 : ~halts (TM_from_str "1RB1RA_1RC1LG_1LC0RD_0RA1LE_0LF---_0LD0LB_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RG_1RC0LD_0LA1RE_0RF---_0RD0RB_1LB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6595_15 : ~halts (TM_from_str "1RB1RC_1LC1LD_0LF0LD_1LE0RA_0LB1LE_1LG1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RD_0RF0RD_1RE0LA_0RB1RE_1RG1LG_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6595_16 : ~halts (TM_from_str "1RB1RC_1RC0LB_0LD0RF_---1LE_1LD0LA_1RG1RA_0LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RB_0RD0LF_---1RE_1RD0RA_1LG1LA_0RF0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6595_17 : ~halts (TM_from_str "1RB1RC_1RC0RD_1LD0RA_---1RE_1LF0LF_0LG1LE_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LD_1RD0LA_---1LE_1RF0RF_0RG1RE_1LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6595_18 : ~halts (TM_from_str "1RB1RD_1LC0LG_1RD1LB_0LF1RE_1RA1LF_---0RA_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_1LD1RB_0RF1LE_1LA1RF_---0LA_0RD1RB") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6595_19 : ~halts (TM_from_str "1RB1RD_1LC0RG_0RA0RD_1RC0LE_1LF1LD_0RF1LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_0LA0LD_1LC0RE_1RF1RD_0LF1RB_---1LF") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6595_20 : ~halts (TM_from_str "1RB1RD_1RC---_0LA0RF_1RE0RA_1LC0LG_1RG0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RA0LF_1LE0LA_1RC0RG_1LG0RG_1RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6595_21 : ~halts (TM_from_str "1RB1RF_1LC0RD_0LF0LD_0RE0LG_0LB1RG_1LA1LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_0RF0RD_0LE0RG_0RB1LG_1RA1RF_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6595_22 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LA1LD_0RE1LF_1RA1RE_0LC0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0RA1RD_0LE1RF_1LA1LE_0RC0LD_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6595_23 : ~halts (TM_from_str "1RB1RG_0RC0LE_0LC1LD_1LA0LD_1LD0RF_1RA---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RE_0RC1RD_1RA0RD_1RD0LF_1LA---_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6595_24 : ~halts (TM_from_str "1RB1RG_1LC0RB_1RF0LD_0LE0LC_1RD1LF_1LC1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_1LF0RD_0RE0RC_1LD1RF_1RC1LA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
