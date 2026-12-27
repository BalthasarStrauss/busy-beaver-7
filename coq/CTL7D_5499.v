(* CTL7D_5499.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5499) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5499_00 : ~halts (TM_from_str "1RB---_1LC1RD_1RC0LD_1RE0RA_0LF0LE_1RE0LG_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1LC0RD_1LE0LA_0RF0RE_1LE0RG_0LC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5499_01 : ~halts (TM_from_str "1RB---_1LC1RG_0RE0LD_0LC0LB_1RF0RG_1RC1RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0LE0RD_0RC0RB_1LF0LG_1LC1LG_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5499_02 : ~halts (TM_from_str "1RB---_1RC0LD_0LD0RA_0LE1LB_0RB0LF_0RE1LG_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_0RD0LA_0RE1RB_0LB0RF_0LE1RG_0RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5499_03 : ~halts (TM_from_str "1RB---_1RC0LG_0LD0RB_0LF1LE_0RG0LF_1RA1LC_0LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_0RD0LB_0RF1RE_0LG0RF_1LA1RC_0RD1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5499_04 : ~halts (TM_from_str "1RB---_1RC0RC_0LD1LF_1LE0RD_0LF0RG_0LE1RA_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_0RD1RF_1RE0LD_0RF0LG_0RE1LA_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5499_05 : ~halts (TM_from_str "1RB---_1RC0RD_0RD1RA_0RE0RB_1LF0RG_0LF0LC_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_0LD1LA_0LE0LB_1RF0LG_0RF0RC_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5499_06 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RF_1LA1LE_0LG0LA_0LF0RB_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LF_1RA1RE_0RG0RA_0RF0LB_1RC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5499_07 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RB_1LE0RD_0LD1LF_0RA0LF_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LB_1RE0LD_0RD1RF_0LA0RF_0RB1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5499_08 : ~halts (TM_from_str "1RB---_1RC1LD_1LB0RG_0RC1LE_1LF0LB_0LA0LB_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RB0LG_0LC1RE_1RF0RB_0RA0RB_1LC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5499_09 : ~halts (TM_from_str "1RB---_1RC1LG_1LD0RE_1LB0LC_1LC1RF_0RB0RC_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1RD0LE_1RB0RC_1RC1LF_0LB0LC_1RC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5499_10 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0RA_1RE0LE_1LF0LD_1RC1LD_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1LD0LA_1LE0RE_1RF0RD_1LC1RD_0RC0LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5499_11 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0LF_0LG0LE_0RF1LF_0LC0RA_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0RF_0RG0RE_0LF1RF_0RC0LA_0LE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5499_12 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0LG_1LA1LE_1LF0RD_1LG0RB_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0RG_1RA1RE_1RF0LD_1RG0LB_1RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5499_13 : ~halts (TM_from_str "1RB0LA_0RC0RD_0LD1RF_1LE1RE_0LF0LA_0RB1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LD_0RD1LF_1RE1LE_0RF0RA_0LB1LG_1LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5499_14 : ~halts (TM_from_str "1RB0LA_0RC0RG_0LD1RF_1LE1RE_1LC0LA_0RB1RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_0RD1LF_1RE1LE_1RC0RA_0LB1LD_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5499_15 : ~halts (TM_from_str "1RB0LA_0RC1LF_1LD1RD_1LA0RE_0RC1RG_1RA1RF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RF_1RD1LD_1RA0LE_0LC1LG_1LA1LF_---0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5499_16 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0LE_1LD1LA_1LF0RB_---1LG_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0RE_1RD1RA_1RF0LB_---1RG_0LE1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5499_17 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_0RC1LE_---0LF_1LG0LD_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_0LC1RE_---0RF_1RG0RD_1RC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5499_18 : ~halts (TM_from_str "1RB0LA_1RC1RD_0LB---_1LE0LE_1LG0RF_1RA1RE_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_0RB---_1RE0RE_1RG0LF_1LA1LE_0LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5499_19 : ~halts (TM_from_str "1RB0LB_0LC1LF_1RG0RD_0RE1LA_1LD1RE_0LG1LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RF_1LG0LD_0LE1RA_1RD1LE_0RG1RD_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5499_20 : ~halts (TM_from_str "1RB0LB_0LC1LF_1RG0RD_0RE1LA_1LD1RE_1LG1LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RF_1LG0LD_0LE1RA_1RD1LE_1RG1RD_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5499_21 : ~halts (TM_from_str "1RB0LB_0LC1LG_1RF0RD_0RE---_1LF1RE_0RE1LA_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RG_1LF0LD_0LE---_1RF1LE_0LE1RA_0RD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5499_22 : ~halts (TM_from_str "1RB0LB_0RC0LG_1RD0LA_1RE0RC_1LF0RA_---1LB_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_1LD0RA_1LE0LC_1RF0LA_---1RB_1RC0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5499_23 : ~halts (TM_from_str "1RB0LB_0RC0RA_1RD1LG_1LE1RD_---1LF_0RD0LC_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LA_1LD1RG_1RE1LD_---1RF_0LD0RC_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5499_24 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD---_0LD1RA_0RF1LC_1LF0RG_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LE_1RD---_0RD1LA_0LF1RC_1RF0LG_0LB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
