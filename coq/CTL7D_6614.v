(* CTL7D_6614.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6614) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6614_00 : ~halts (TM_from_str "1RB0LF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_---1RG_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_---1LG_1RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6614_01 : ~halts (TM_from_str "1RB0LF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_0LG1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_0RG1LF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6614_02 : ~halts (TM_from_str "1RB0LF_0LC0RF_0RD0LD_1LC1LE_1RA0RC_1LD1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LF_0LD0RD_1RC1RE_1LA0LC_1RD1LG_1LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6614_03 : ~halts (TM_from_str "1RB0LF_0LC1RE_0LD1LC_0RA0LC_1RD0RF_1RG0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LE_0RD1RC_0LA0RC_1LD0LF_1LG0LD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6614_04 : ~halts (TM_from_str "1RB0LF_0RC1RA_1RD0RD_1LE0RE_0RB1RF_1LA1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1LD0LD_1RE0LE_0LB1LF_1RA1LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6614_05 : ~halts (TM_from_str "1RB0LF_1RC1RD_1LB0LE_0RF1LE_1LB0RA_1LC1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_1RB0RE_0LF1RE_1RB0LA_1RC1LG_0RE---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6614_06 : ~halts (TM_from_str "1RB0LG_0LC0RC_0RA1RD_1LD0LE_0LF1LE_1LB0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LC_0LA1LD_1RD0RE_0RF1RE_1RB0RA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6614_07 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LD1LA_1LE1RG_0RF1LB_---0RA_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RD1RA_1RE1LG_0LF1RB_---0LA_1RD0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6614_08 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RF1RD_1LG1LE_1LA0LE_0LC0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1LF1LD_1RG1RE_1RA0RE_0RC0LB_---0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6614_09 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RD0LC_0LE0RB_1LA0RD_1LG1LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1LD0RC_0RE0LB_1RA0LD_1RG1RE_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6614_10 : ~halts (TM_from_str "1RB0RA_0LC0RF_0LG1LD_0LE1RD_1LF0LA_1RA1LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LF_0RG1RD_0RE1LD_1RF0RA_1LA1RB_---1LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6614_11 : ~halts (TM_from_str "1RB0RA_0RC0LE_1RD1LF_1LE0LD_0RF0LD_1RF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RE_1LD1RF_1RE0RD_0LF0RD_1LF1LG_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6614_12 : ~halts (TM_from_str "1RB0RA_0RC0RE_1LD1LG_0LE1LC_1LF1LD_1RA0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LE_1RD1RG_0RE1RC_1RF1RD_1LA0LE_0RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6614_13 : ~halts (TM_from_str "1RB0RA_0RC0RF_1LD1LE_0RC1LC_0LF---_1LG1LD_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LF_1RD1RE_0LC1RC_0RF---_1RG1RD_1LA0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6614_14 : ~halts (TM_from_str "1RB0RA_1LC0LF_0RF0LD_1LE0RG_1LB1RD_0LG1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RF_0LF0RD_1RE0LG_1RB1LD_0RG1LA_1RB---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6614_15 : ~halts (TM_from_str "1RB0RA_1RC0LG_0LD1RD_0RA0RE_1RF---_1LG1LB_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RG_0RD1LD_0LA0LE_1LF---_1RG1RB_0LC0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6614_16 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1LE_1RA0LC_0LC1LF_1LE0LG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LC_1RD1RE_1LA0RC_0RC1RF_1RE0RG_0LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6614_17 : ~halts (TM_from_str "1RB0RA_1RC0RE_0RD0RA_0LE1LF_1LB1LD_1LD1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LE_0LD0LA_0RE1RF_1RB1RD_1RD1RG_0LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6614_18 : ~halts (TM_from_str "1RB0RA_1RC1LF_1LD1LE_1RA0RC_0LC1LG_---1RD_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RF_1RD1RE_1LA0LC_0RC1RG_---1LD_1RE0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6614_19 : ~halts (TM_from_str "1RB0RB_0LC1RE_1LD1LB_1LA0LB_0RB0RF_0RG---_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LE_1RD1RB_1RA0RB_0LB0LF_0LG---_1RB0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6614_20 : ~halts (TM_from_str "1RB0RB_1RC0LA_1LD0RA_---0LE_0LG0LF_1LA0LC_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RA_1RD0LA_---0RE_0RG0RF_1RA0RC_1RB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6614_21 : ~halts (TM_from_str "1RB0RB_1RC1LF_0LD0RF_0LE1LD_0RF1RC_1RG0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RF_0RD0LF_0RE1RD_0LF1LC_1LG0RA_---0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6614_22 : ~halts (TM_from_str "1RB0RB_1RC1LG_0RD1RA_1LE0LB_1LF---_1RC1LF_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RG_0LD1LA_1RE0RB_1RF---_1LC1RF_0RD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6614_23 : ~halts (TM_from_str "1RB0RB_1RC1LG_1RD0RA_1RE---_1LE0LF_1LB0LF_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RG_1LD0LA_1LE---_1RE0RF_1RB0RF_1RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6614_24 : ~halts (TM_from_str "1RB0RC_0RC0LC_1RD1RA_1RE0LF_1LF---_0RB1LG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RC_1LD1LA_1LE0RF_1RF---_0LB1RG_0RF1RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
