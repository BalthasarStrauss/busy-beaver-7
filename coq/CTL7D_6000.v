(* CTL7D_6000.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6000) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6000_00 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_0RA0LF_1RA---_0LC0LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_0LA0RF_1LA---_0RC0RG_0RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6000_01 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LD0LC_0RE1LF_0RA1LA_---1LG_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_0RD0RC_0LE1RF_0LA1RA_---1RG_1LC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6000_02 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RA0LD_1LC0LF_1LB1RA_0LA0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_0LA0RD_1RC0RF_1RB1LA_0RA0RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6000_03 : ~halts (TM_from_str "1RB0RE_1LC1RF_0RE0LD_0LC0LB_1LA0RF_0RA1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_0LE0RD_0RC0RB_1RA0LF_0LA1RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6000_04 : ~halts (TM_from_str "1RB0RE_1RC---_0LD0LA_1LC1LE_1RG1LF_0LE1LB_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0RD0RA_1RC1RE_1LG1RF_0RE1RB_1RD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6000_05 : ~halts (TM_from_str "1RB0RF_0RC0LA_1LD0RF_0LE1LG_0LF1LC_1RA0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RA_1RD0LF_0RE1RG_0RF1RC_1LA0RC_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6000_06 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD---_0LD1RA_1LE0RA_1LA1LG_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD---_0RD1LA_1RE0LA_1RA1RG_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6000_07 : ~halts (TM_from_str "1RB0RF_1LC---_0RA1LD_0LE1LC_1RF1LD_1RG0LB_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0LA1RD_0RE1RC_1LF1RD_1LG0RB_1LA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6000_08 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RB0LD_0LE1RB_0LC1RA_1RD1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_0LB0RD_0RE1LB_0RC1LA_1LD1RG_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6000_09 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LE0LD_0RB0LC_0RA0LG_1RB1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RA_0RE0RD_0LB0RC_0LA0RG_1LB1LF_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6000_10 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_0LB1LG_1LF---_1LA0RA_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE0RD_0RB1RG_1RF---_1RA0LA_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6000_11 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_0RC1LG_1LF---_1LA0RA_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE0RD_0LC1RG_1RF---_1RA0LA_0RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6000_12 : ~halts (TM_from_str "1RB0RF_1LC1RD_---1RB_1RE1RA_1LF0RB_0LG1LF_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_---1LB_1LE1LA_1RF0LB_0RG1RF_0LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6000_13 : ~halts (TM_from_str "1RB0RF_1LC1RD_1LD1LC_0RE0LE_0LG0RA_---0LD_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_1RD1RC_0LE0RE_0RG0LA_---0RD_1LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6000_14 : ~halts (TM_from_str "1RB0RF_1RC0LF_1LD1RG_---0LE_1LA1LE_0RG1LF_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_1RD1LG_---0RE_1RA1RE_0LG1RF_0LD1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6000_15 : ~halts (TM_from_str "1RB0RG_0LC0RF_0LD1LC_0LE0LC_0RE1LA_1RA1LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LF_0RD1RC_0RE0RC_0LE1RA_1LA1RB_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6000_16 : ~halts (TM_from_str "1RB0RG_0LC1LB_---1LD_1RE0RB_1LG0RF_0RG1RF_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RB_---1RD_1LE0LB_1RG0LF_0LG1LF_1RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6000_17 : ~halts (TM_from_str "1RB0RG_0RC0LF_0RD1LE_1LB---_0LE1RA_1LF1LA_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_0LD1RE_1RB---_0RE1LA_1RF1RA_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6000_18 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD---_0LD1RA_0RB0RF_1LF0RA_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_1RD---_0RD1LA_0LB0LF_1RF0LA_0RF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6000_19 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LB1RC_1LE0LF_---0RD_0LA1LA_0RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_1RB1LC_1RE0RF_---0LD_0RA1RA_0LG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6000_20 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD1LE_0LE---_1LF0LC_1LA0RF_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1RD1RE_0RE---_1RF0RC_1RA0LF_1RD0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6000_21 : ~halts (TM_from_str "1RB0RG_1LC---_0LC1RD_1RE0RB_0RB0RF_1LF0RA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0RC1LD_1LE0LB_0LB0LF_1RF0LA_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6000_22 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LE0LD_0LB0LA_0RF---_0RA0RF_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RE0RD_0RB0RA_0LF---_0LA0LF_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6000_23 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LA1LD_0RE0LC_1RA1RF_1LC1RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RA1RD_0LE0RC_1LA1LF_1RC1LE_1LB---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6000_24 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RC0LD_1RA0LE_0RG0RF_0LF1LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0LC0RD_1LA0RE_0LG0LF_0RF1RC_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
