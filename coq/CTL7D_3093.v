(* CTL7D_3093.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3093) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3093_00 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RB1LD_1LE1LB_1RA0LG_0RD1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LB1RD_1RE1RB_1LA0RG_0LD1RC_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3093_01 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RE1RD_1RG1RC_1LA1LE_1RG0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1LE1LD_1LG1LC_1RA1RE_1LG0RA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3093_02 : ~halts (TM_from_str "1RB1LF_1LC1RC_0RG1LD_1LE0LA_1RF0LF_1LE1RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LC_0LG1RD_1RE0RA_1LF0RF_1RE1LB_---1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3093_03 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LF1LD_0RB1LE_---0RA_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1RF1RD_0LB1RE_---0LA_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3093_04 : ~halts (TM_from_str "1RB1LF_1RC---_0LD1RA_1LA0RE_1RD1LE_1LC0LG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_0RD1LA_1RA0LE_1LD1RE_1RC0RG_1RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3093_05 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD1RA_1RE0RE_0RF---_0LG0LA_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD1LA_1LE0LE_0LF---_0RG0RA_1RB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3093_06 : ~halts (TM_from_str "1RB1LF_1RC0RA_1LD0RE_0LE0LC_1LA0LF_1LG0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_1RD0LE_0RE0RC_1RA0RF_1RG0LC_---0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3093_07 : ~halts (TM_from_str "1RB1LF_1RC0RD_0LD0RG_1RE1LD_---1RA_0LG0LA_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_0RD0LG_1LE1RD_---1LA_0RG0RA_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3093_08 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LD0RF_1LF1LE_1RA1LD_1LA0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_0RD0LF_1RF1RE_1LA1RD_1RA0RD_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3093_09 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RF_1RA0LE_1RB0LD_0LF0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD1LF_1LA0RE_1LB0RD_0RF0LD_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3093_10 : ~halts (TM_from_str "1RB1LF_1RC1LG_1RD0LF_0LE1RB_1LA0RD_---0LE_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RG_1LD0RF_0RE1LB_1RA0LD_---0RE_1LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3093_11 : ~halts (TM_from_str "1RB1LF_1RC1RB_1LD0RA_0RG1LE_---1LA_0LA1LC_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LB_1RD0LA_0LG1RE_---1RA_0RA1RC_1RB0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3093_12 : ~halts (TM_from_str "1RB1LF_1RC1RG_0LD1RA_0RA1LE_---0RA_1LG0RA_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_0RD1LA_0LA1RE_---0LA_1RG0LA_1RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3093_13 : ~halts (TM_from_str "1RB1LG_0LC1LD_1RB1LA_0RF1RE_---1RD_1RC0RG_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RD_1LB1RA_0LF1LE_---1LD_1LC0LG_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3093_14 : ~halts (TM_from_str "1RB1LG_0RC0LF_0RD1RD_1RE0RD_1LB0LA_1LE---_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_0LD1LD_1LE0LD_1RB0RA_1RE---_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3093_15 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD1RA_1LE---_1LF1LA_1LE0LA_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_1RD1LA_1RE---_1RF1RA_1RE0RA_0RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3093_16 : ~halts (TM_from_str "1RB1LG_0RC0RE_0RD1RF_1LE0LF_0LA1RB_1LD0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LE_0LD1LF_1RE0RF_0RA1LB_1RD0RE_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3093_17 : ~halts (TM_from_str "1RB1LG_0RC1RB_0RD0LA_1LE0RA_1LF---_1LA1LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_0LD0RA_1RE0LA_1RF---_1RA1RG_1RD0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3093_18 : ~halts (TM_from_str "1RB1LG_0RC1RE_1RD1RB_0RE---_1LF1LC_0LB1LA_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LE_1LD1LB_0LE---_1RF1RC_0RB1RA_0RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3093_19 : ~halts (TM_from_str "1RB1LG_1LB1RC_1LA0RD_0RE1RB_0LF---_1RC0LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB1LC_1RA0LD_0LE1LB_0RF---_1LC0RG_0RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3093_20 : ~halts (TM_from_str "1RB1LG_1LB1RC_1RG0RD_1RE1RB_1LF---_0LG1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB1LC_1LG0LD_1LE1LB_1RF---_0RG1RG_1RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3093_21 : ~halts (TM_from_str "1RB1LG_1LC0LE_1RA1LD_1LE1LC_1LF0RC_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_1LA1RD_1RE1RC_1RF0LC_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3093_22 : ~halts (TM_from_str "1RB1LG_1LC0LE_1RC1LD_1LC1LE_0LF0RF_1RA0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_1LC1RD_1RC1RE_0RF0LF_1LA0RA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3093_23 : ~halts (TM_from_str "1RB1LG_1LC0LF_0LE1LD_1LB1LF_1RA0LA_0RB0RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_0RE1RD_1RB1RF_1LA0RA_0LB0LE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3093_24 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LB0LD_1LE0LA_0RF1RC_1RD1RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1RB0RD_1RE0RA_0LF1LC_1LD1LA_1LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
