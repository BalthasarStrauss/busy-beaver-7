(* CTL7D_233.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 233) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_233_00 : ~halts (TM_from_str "1RB0LA_1RC---_1RD1RA_1LE1LG_1LF0LF_1RA0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD1LA_1RE1RG_1RF0RF_1LA0RE_---0LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_233_01 : ~halts (TM_from_str "1RB0LA_1RC---_1RD1RA_1LE1LG_1LF0LF_1RA0LE_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD1LA_1RE1RG_1RF0RF_1LA0RE_0LC0LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_233_02 : ~halts (TM_from_str "1RB0LA_1RC---_1RD1RG_1LE0LG_1LF0LF_1RA0LE_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD1LG_1RE0RG_1RF0RF_1LA0RE_1LB0LF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_233_03 : ~halts (TM_from_str "1RB0LA_1RC0LA_1RD1LE_0RE1RF_0LF0RB_1LA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RA_1LD1RE_0LE1LF_0RF0LB_1RA1LG_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_233_04 : ~halts (TM_from_str "1RB0LA_1RC0LB_0LD0RE_1LE1LD_0RF1LA_1RC1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RB_0RD0LE_1RE1RD_0LF1RA_1LC1LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_233_05 : ~halts (TM_from_str "1RB0LA_1RC0LB_0RD0RE_0LE0RG_1RD1LF_1LB1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RB_0LD0LE_0RE0LG_1LD1RF_1RB1RF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_233_06 : ~halts (TM_from_str "1RB0LA_1RC0LC_0RD1RE_0LE0RF_1LA0RA_1RE0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RC_0LD1LE_0RE0LF_1RA0LA_1LE0LG_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_233_07 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LB1LE_0LA1LC_0RD0RF_1RG1RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_1RB1RE_0RA1RC_0LD0LF_1LG1LE_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_233_08 : ~halts (TM_from_str "1RB0LA_1RC0LD_1RD1RF_0LB1LE_0LA1LB_0RG0RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_1LD1LF_0RB1RE_0RA1RB_0LG0LE_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_233_09 : ~halts (TM_from_str "1RB0LA_1RC0LF_0RD0RE_0LE0RA_1LB1RE_0LG1LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RF_0LD0LE_0RE0LA_1RB1LE_0RG1RD_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_233_10 : ~halts (TM_from_str "1RB0LA_1RC0LF_0RD1RG_1RE---_0LF1RA_0LC1LF_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RF_0LD1LG_1LE---_0RF1LA_0RC1RF_0RB0LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_233_11 : ~halts (TM_from_str "1RB0LA_1RC0LF_0RD1RG_1RE---_1RF1RA_0LC1LF_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RF_0LD1LG_1LE---_1LF1LA_0RC1RF_0RB0LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_233_12 : ~halts (TM_from_str "1RB0LA_1RC0LG_0RD1RA_0RE0RG_1LE1LF_1RC1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RG_0LD1LA_0LE0LG_1RE1RF_1LC1RF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_233_13 : ~halts (TM_from_str "1RB0LA_1RC0LG_0RD1RF_1RE---_1RF1RA_0LB0RA_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RG_0LD1LF_1LE---_1LF1LA_0RB0LA_0RC1RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_233_14 : ~halts (TM_from_str "1RB0LA_1RC0RA_0RD0RG_1RE---_0LF1RA_0LC1LF_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_0LD0LG_1LE---_0RF1LA_0RC1RF_0RE1RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_233_15 : ~halts (TM_from_str "1RB0LA_1RC0RA_0RD0RG_1RE---_0LF1RA_0LC1LF_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_0LD0LG_1LE---_0RF1LA_0RC1RF_0RE1RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_233_16 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RA_---0LE_1LG1LF_1LA1LE_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LA_---0RE_1RG1RF_1RA1RE_0LC1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_233_17 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RD_0RG0LE_0RF1LE_1LD0LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LD_0LG0RE_0LF1RE_1RD0RB_---1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_233_18 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RF_1RG0LE_1RF1LE_1RG1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LF_1LG0RE_1LF1RE_1LG1RD_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_233_19 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_---0LE_0RF1LE_1LA0LB_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_---0RE_0LF1RE_1RA0RB_0LD1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_233_20 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RA_1LG0LE_1LB1LF_1RF0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LA_1RG0RE_1RB1RF_1LF0RD_---1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_233_21 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RB_1LG1LE_0RA1LF_1LE0LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LB_1RG1RE_0LA1RF_1RE0RD_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_233_22 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RG_0RA0LE_1LB1LF_1RF0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LG_0LA0RE_1RB1RF_1LF0RD_1LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_233_23 : ~halts (TM_from_str "1RB0LA_1RC0RB_0RD0RG_1RE---_0LF1RA_0LC1LF_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LB_0LD0LG_1LE---_0RF1LA_0RC1RF_0RE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_233_24 : ~halts (TM_from_str "1RB0LA_1RC0RC_0RD1RF_1LE0RE_1LA1RE_0LG1RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LC_0LD1LF_1RE0LE_1RA1LE_0RG1LB_---0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
