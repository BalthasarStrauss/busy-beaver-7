(* CTL7D_5656.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5656) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5656_00 : ~halts (TM_from_str "1RB1RA_1LC0LB_0RA1LD_0RE1LB_---1RF_1RG0RF_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RB_0LA1RD_0LE1RB_---1LF_1LG0LF_0RD1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5656_01 : ~halts (TM_from_str "1RB1RA_1LC0LD_1RD0RC_1LE0LA_1LG0LF_1LE---_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_1LD0LC_1RE0RA_1RG0RF_1RE---_0RB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5656_02 : ~halts (TM_from_str "1RB1RA_1LC1RA_1RE0LD_0RE1LF_0RA---_0LG0LC_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LA_1LE0RD_0LE1RF_0LA---_0RG0RC_1LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5656_03 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RD0LD_1RA0LG_1RF---_0RC0LA_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0LD0RD_1LA0RG_1LF---_0LC0RA_1RA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5656_04 : ~halts (TM_from_str "1RB1RA_1RC0RA_1RD0RE_1LE1LF_0RG0LF_1LC1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LA_1LD0LE_1RE1RF_0LG0RF_1RC1RD_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5656_05 : ~halts (TM_from_str "1RB1RA_1RC0RB_0RD0LG_1LE0RE_1LF---_1LG0LA_1LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_0LD0RG_1RE0LE_1RF---_1RG0RA_1RG1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5656_06 : ~halts (TM_from_str "1RB1RA_1RC1RD_1LD0RA_0RG0LE_1LF0LF_0LD0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LD_1RD0LA_0LG0RE_1RF0RF_0RD0LA_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5656_07 : ~halts (TM_from_str "1RB1RB_1RC0LD_1LA1RE_1LB1LE_0RF0RB_1RD1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RD_1RA1LE_1RB1RE_0LF0LB_1LD1LG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5656_08 : ~halts (TM_from_str "1RB1RC_1LC0LG_1RA0LD_0RC1LE_0LF1LD_1LB1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RG_1LA0RD_0LC1RE_0RF1RD_1RB1RB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5656_09 : ~halts (TM_from_str "1RB1RC_1LC0RC_1RA0LD_0LE1LF_1LA1LG_0RB1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LC_1LA0RD_0RE1RF_1RA1RG_0LB1RF_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5656_10 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0RD_---0LE_1LF1LC_0RG0LD_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1LA0LD_---0RE_1RF1RC_0LG0RD_0RE1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5656_11 : ~halts (TM_from_str "1RB1RC_1LC1LB_1LD1RA_1RE0LD_1LF1RG_---0RC_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RB_1RD1LA_1LE0RD_1RF1LG_---0LC_0RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5656_12 : ~halts (TM_from_str "1RB1RC_1RC---_1LD0RG_0RF1LE_1LG0LD_1LD1RF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1RD0LG_0LF1RE_1RG0RD_1RD1LF_1LA0RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5656_13 : ~halts (TM_from_str "1RB1RD_0LC1LF_0RA0RD_1RE0LF_1LD0RC_1LG1LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RF_0LA0LD_1LE0RF_1RD0LC_1RG1RB_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5656_14 : ~halts (TM_from_str "1RB1RD_0LC1RC_0RE1LD_1RA0LE_1RG0LF_0LD0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LC_0LE1RD_1LA0RE_1LG0RF_0RD0RC_0RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5656_15 : ~halts (TM_from_str "1RB1RD_0RC1RA_0RD0LA_1LE0LB_0LF---_1LF1LG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LA_0LD0RA_1RE0RB_0RF---_1RF1RG_0LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5656_16 : ~halts (TM_from_str "1RB1RD_1LC---_0LC1RA_1LE0LE_0RF0RE_0RB0RG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC1LA_1RE0RE_0LF0LE_0LB0LG_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5656_17 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RC0LD_1LE0RG_1RB0LF_0LC1RF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1LC0RD_1RE0LG_1LB0RF_0RC1LF_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5656_18 : ~halts (TM_from_str "1RB1RD_1LC0RG_0LE1RA_1LE0RD_1LC0LF_0RC1LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_0RE1LA_1RE0LD_1RC0RF_0LC1RF_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5656_19 : ~halts (TM_from_str "1RB1RD_1LC1LE_---1RA_0LB1RF_1LG0RD_1LB1RB_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_---1LA_0RB1LF_1RG0LD_1RB1LB_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5656_20 : ~halts (TM_from_str "1RB1RD_1LC1RA_0LE0RD_0LG0RB_1LF---_0RA1LD_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_0RE0LD_0RG0LB_1RF---_0LA1RD_0RC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5656_21 : ~halts (TM_from_str "1RB1RD_1RC1LG_1LD1LF_1LE1RA_1RB0LC_---0LG_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RG_1RD1RF_1RE1LA_1LB0RC_---0RG_1RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5656_22 : ~halts (TM_from_str "1RB1RE_0LC0LA_0LG1LD_1LE0LB_0RF0RE_1LB1RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RA_0RG1RD_1RE0RB_0LF0LE_1RB1LF_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5656_23 : ~halts (TM_from_str "1RB1RE_0LC0LF_---1LD_1RA1LF_1RD1RF_1LG0RA_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RF_---1RD_1LA1RF_1LD1LF_1RG0LA_0RD1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5656_24 : ~halts (TM_from_str "1RB1RE_0LC0RF_1LD0LC_1LE0LD_0RF0LG_0RA1RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LF_1RD0RC_1RE0RD_0LF0RG_0LA1LF_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
