(* CTL7D_5871.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5871) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5871_00 : ~halts (TM_from_str "1RB0RE_1LC0RB_1LD0LC_1LE1LG_0RF1RB_0LA1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LB_1RD0RC_1RE1RG_0LF1LB_0RA1LA_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5871_01 : ~halts (TM_from_str "1RB0RE_1LC1LF_0RE1LD_1LB0LD_0RD1RE_1LG0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_0LE1RD_1RB0RD_0LD1LE_1RG0LA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5871_02 : ~halts (TM_from_str "1RB0RE_1LC1LG_0RE1LD_0RA---_1LF1RE_1RD1LB_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_0LE1RD_0LA---_1RF1LE_1LD1RB_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5871_03 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RG0LD_0RE1LF_1LA0RE_1LE0LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0LG0RD_0LE1RF_1RA0LE_1RE0RC_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5871_04 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_0RA0LF_1RA0LF_0LE0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_0LA0RF_1LA0RF_0RE0RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5871_05 : ~halts (TM_from_str "1RB0RE_1LC1RE_0LE1LD_0LC0LB_0RF1LG_0RA0LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_0RE1RD_0RC0RB_0LF1RG_0LA0RF_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5871_06 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RC0LD_0RD1LE_0LF0LE_0RA0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LC0RD_0LD1RE_0RF0RE_0LA0LC_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5871_07 : ~halts (TM_from_str "1RB0RE_1RC---_0LD0LA_1LC1LE_1RG0LF_1RC1LB_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0RD0RA_1RC1RE_1LG0RF_1LC1RB_1RD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5871_08 : ~halts (TM_from_str "1RB0RE_1RC0LG_1RD1RA_1LE---_1RF1LE_---1RB_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_1LD1LA_1RE---_1LF1RE_---1LB_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5871_09 : ~halts (TM_from_str "1RB0RF_0LC---_1LD1LC_1LE1RD_0RA0LG_1LG1RA_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RD1RC_1RE1LD_0LA0RG_1RG1LA_1RE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5871_10 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LD---_1LE0RC_1LA0LE_0RG1RG_0LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LD_1RD---_1RE0LC_1RA0RE_0LG1LG_0RD1LF") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5871_11 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD---_0LD1RA_1LE0RA_1RG0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD---_0RD1LA_1RE0LA_1LG0LB_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5871_12 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD1LA_0LD1RA_0LF---_1LF0RG_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD1RA_0RD1LA_0RF---_1RF0LG_0LB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5871_13 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD1LA_0LD1RA_1LE0RA_1RG0RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD1RA_0RD1LA_1RE0LA_1LG0LB_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5871_14 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD1LA_0LD1RA_1LE1RC_---0RG_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD1RA_0RD1LA_1RE1LC_---0LG_1RB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5871_15 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LG1LD_1LE---_1LA1RA_0LF0LC_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RG1RD_1RE---_1RA1LA_0RF0RC_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5871_16 : ~halts (TM_from_str "1RB0RF_1LC0RB_1RD0LC_1LE1RA_1LC1LB_1RG0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_1LD0RC_1RE1LA_1RC1RB_1LG0LE_0LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5871_17 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LD_0LE0LC_1RA0LB_0LG---_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD0RD_0RE0RC_1LA0RB_0RG---_1LG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5871_18 : ~halts (TM_from_str "1RB0RF_1LC1LG_0LB0LD_1LE1LC_0RA0LA_1RF1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_0RB0RD_1RE1RC_0LA0RA_1LF1LA_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5871_19 : ~halts (TM_from_str "1RB0RF_1LC1LG_0LD1LB_0RE0LG_1LD0RA_1RA1RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_0RD1RB_0LE0RG_1RD0LA_1LA1LE_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5871_20 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LE0LD_1LC1LF_1LF0LG_0RB0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RE0RD_1RC1RF_1RF0RG_0LB0RC_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5871_21 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LA0LD_1RA0LE_0RF1LF_1RD0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RA0RD_1LA0RE_0LF1RF_1LD0LG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5871_22 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_1LB1LG_1LF---_1LA0RF_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE0RD_1RB1RG_1RF---_1RA0LF_1RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5871_23 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LF0LD_0RE0LG_1LB0LC_1LA0RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RF0RD_0LE0RG_1RB0RC_1RA0LF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5871_24 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LG0LD_1LA1LE_0RB0LC_1LA0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RG0RD_1RA1RE_0LB0RC_1RA0LA_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
