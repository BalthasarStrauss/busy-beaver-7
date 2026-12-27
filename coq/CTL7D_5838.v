(* CTL7D_5838.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5838) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5838_00 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD0RE_1LE0LE_1RA---_0RG0LB_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_0LD0LE_1RE0RE_1LA---_0LG0RB_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5838_01 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0RG_1LE---_0RB1LF_0LA1LE_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1LD0LG_1RE---_0LB1RF_0RA1RE_1LB0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5838_02 : ~halts (TM_from_str "1RB1LF_1RC1RD_0RD---_1RE1RA_1LF0LG_0LG0LE_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_0LD---_1LE1LA_1RF0RG_0RG0RE_0LC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5838_03 : ~halts (TM_from_str "1RB1LF_1RC1RG_0RD---_1RE1RD_1LA0RD_0LE0LF_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_0LD---_1LE1LD_1RA0LD_0RE0RF_1LB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5838_04 : ~halts (TM_from_str "1RB1LG_0LB0RC_1RD---_0LE1RA_1LF1LE_0RD0LG_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB0LC_1LD---_0RE1LA_1RF1RE_0LD0RG_0LF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5838_05 : ~halts (TM_from_str "1RB1LG_0LB1RC_0RD0LG_0LE1RA_1LF---_0RF1LC_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RB1LC_0LD0RG_0RE1LA_1RF---_0LF1RC_0RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5838_06 : ~halts (TM_from_str "1RB1LG_0RC0LC_0LD1RA_1LE---_0RE1LF_0RC0LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RC_0RD1LA_1RE---_0LE1RF_0LC0RG_0RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5838_07 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD0RF_1LB---_1LB0LG_1LD1RC_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD0LF_1RB---_1RB0RG_1RD1LC_0RA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5838_08 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD1LA_0LE0RF_0RF0LC_0RB1RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_1RD1RA_0RE0LF_0LF0RC_0LB1LD_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5838_09 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LD0RB_1LD0LE_1LF---_0LA1RB_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LD_1RD0LB_1RD0RE_1RF---_0RA1LB_0RE1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5838_10 : ~halts (TM_from_str "1RB1LG_1LC0RA_0LG0LD_0LE0LC_0RF1LD_0RB0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_0RG0RD_0RE0RC_0LF1RD_0LB0LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5838_11 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA0LD_0RB0LF_0RD1LE_1RD---_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA0RD_0LB0RF_0LD1RE_1LD---_0RE0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5838_12 : ~halts (TM_from_str "1RB1LG_1LC0RE_1RD1LD_1LA1RG_---1RF_0RB1RA_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1LD1RD_1RA1LG_---1LF_0LB1LA_1LC0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5838_13 : ~halts (TM_from_str "1RB1LG_1RC---_1LD0RD_1RE1RD_1LF0LD_0LA0LG_0LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1RD0LD_1LE1LD_1RF0RD_0RA0RG_0RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5838_14 : ~halts (TM_from_str "1RB1LG_1RC0RA_1RD1RG_1LE0LD_0RB0LF_1LB1LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_1LD1LG_1RE0RD_0LB0RF_1RB1RD_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5838_15 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD1RA_1LF0RE_---0RC_0LG1LE_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1RD1LA_1RF0LE_---0LC_0RG1RE_1RC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5838_16 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD---_0RF0LE_1RA1LA_0LE0RA_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD---_0LF0RE_1LA1RA_0RE0LA_0RC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5838_17 : ~halts (TM_from_str "1RB1LG_1RC0RG_0RD1RB_0LD1RE_1RF---_0LA0RF_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LG_0LD1LB_0RD1LE_1LF---_0RA0LF_1RF0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5838_18 : ~halts (TM_from_str "1RB1RA_0LB1RC_1LD0LF_0RB1LE_0RF1LG_---0RA_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RB1LC_1RD0RF_0LB1RE_0LF1RG_---0LA_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5838_19 : ~halts (TM_from_str "1RB1RA_1LC0LD_1RF1LD_0RA1LE_0RA0LB_0RG1RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_1LF1RD_0LA1RE_0LA0RB_0LG1LC_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5838_20 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LG1LD_1LA1LE_0LB0LF_0RD0LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1RG1RD_1RA1RE_0RB0RF_0LD0RD_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5838_21 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LG1LD_1LA1LE_0LB0LF_0RG0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1RG1RD_1RA1RE_0RB0RF_0LG0RD_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5838_22 : ~halts (TM_from_str "1RB1RA_1LC1LA_1RD0LC_0RE0RF_0LB1RF_0RG---_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RA_1LD0RC_0LE0LF_0RB1LF_0LG---_1RA0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5838_23 : ~halts (TM_from_str "1RB1RA_1LC1LF_1LD0LB_1LE---_1RA0RE_1LG0LG_0LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_1RD0RB_1RE---_1LA0LE_1RG0RG_0RF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5838_24 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LD---_0RA1LE_1RG0LF_0RG0LB_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_1RD---_0LA1RE_1LG0RF_0LG0RB_1RD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
