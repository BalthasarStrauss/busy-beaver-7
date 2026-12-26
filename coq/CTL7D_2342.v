(* CTL7D_2342.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2342) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2342_00 : ~halts (TM_from_str "1RB1RC_1RC0LF_0RD0RA_1LE0LG_1LB1RE_0LA0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RF_0LD0LA_1RE0RG_1RB1LE_0RA0RD_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2342_01 : ~halts (TM_from_str "1RB1RC_1RC0RB_1LC0RD_1RG1LE_0LF---_1LG0LD_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LB_1RC0LD_1LG1RE_0RF---_1RG0RD_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2342_02 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD0RF_1RA0LE_1RB0LD_1RA1RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1RD0LF_1LA0RE_1LB0RD_1LA1LE_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2342_03 : ~halts (TM_from_str "1RB1RC_1RC1RA_1LD0RE_0LF1LC_0RF0LC_1RG0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LA_1RD0LE_0RF1RC_0LF0RC_1LG0RF_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2342_04 : ~halts (TM_from_str "1RB1RC_1RC1RD_1LD0RF_0LG1LE_1LG0LA_0RB1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LD_1RD0LF_0RG1RE_1RG0RA_0LB1LF_---0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2342_05 : ~halts (TM_from_str "1RB1RD_0LC---_1LE1LD_1LC0RG_1LF0LC_1RD0RA_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC---_1RE1RD_1RC0LG_1RF0RC_1LD0LA_0LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2342_06 : ~halts (TM_from_str "1RB1RD_0LC0RA_---1LD_1RA1LE_0LG0LF_0RG0LD_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_---1RD_1LA1RE_0RG0RF_0LG0RD_0RA1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2342_07 : ~halts (TM_from_str "1RB1RD_0LC1LB_1LD1LC_0RE1LG_0RF1RE_1RA0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RB_1RD1RC_0LE1RG_0LF1LE_1LA0RB_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2342_08 : ~halts (TM_from_str "1RB1RD_0LC1RA_---1LD_1RB1LE_1RG0LF_1LE1LG_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1LA_---1RD_1LB1RE_1LG0RF_1RE1RG_0RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2342_09 : ~halts (TM_from_str "1RB1RD_0RC0LD_1LA0LF_---1LE_1LF0LB_0RG1RF_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RD_1RA0RF_---1RE_1RF0RB_0LG1LF_1RC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2342_10 : ~halts (TM_from_str "1RB1RD_0RC1LC_1LD0LC_0LE0RF_1LF0RA_1LG0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RC_1RD0RC_0RE0LF_1RF0LA_1RG0LB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2342_11 : ~halts (TM_from_str "1RB1RD_0RC1RD_1LD0RG_1LE0RA_1LF1LD_1RG0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LD_1RD0LG_1RE0LA_1RF1RD_1LG0RE_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2342_12 : ~halts (TM_from_str "1RB1RD_1LC0LF_0LE1LD_0RD0LB_1RA1RF_1RA1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_0RE1RD_0LD0RB_1LA1LF_1LA1RG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2342_13 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RE1LD_1RB1LC_0RG1LF_---0LG_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1LE1RD_1LB1RC_0LG1RF_---0RG_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2342_14 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RE1LD_1RB1LC_1RB1LF_---0LG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1LE1RD_1LB1RC_1LB1RF_---0RG_1LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2342_15 : ~halts (TM_from_str "1RB1RD_1LC0RE_---1LD_1LE1RF_1RD1LG_0RC0RA_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_---1RD_1RE1LF_1LD1RG_0LC0LA_1LD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2342_16 : ~halts (TM_from_str "1RB1RD_1LC1LA_1RA0LB_1LB0RE_1LF1RA_0RF0RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_1LA0RB_1RB0LE_1RF1LA_0LF0LG_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2342_17 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RA0LC_---0RE_1RF1RE_1RC0LG_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_0LA0RC_---0LE_1LF1LE_1LC0RG_1RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2342_18 : ~halts (TM_from_str "1RB1RD_1LC1LB_1LD0LC_1RE1RA_1LC1RF_0RD1RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1RD0RC_1LE1LA_1RC1LF_0LD1LG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2342_19 : ~halts (TM_from_str "1RB1RD_1LC1LG_1RA0LB_0RE0LC_1RA1RF_1LD---_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RG_1LA0RB_0LE0RC_1LA1LF_1RD---_0RD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2342_20 : ~halts (TM_from_str "1RB1RD_1LC1RA_0LE1LD_0RB0LF_0RF1LE_1RG0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_0RE1RD_0LB0RF_0LF1RE_1LG0RC_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2342_21 : ~halts (TM_from_str "1RB1RD_1LC1RB_0LF1LD_1LA1LE_---0LC_1RG1LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_0RF1RD_1RA1RE_---0RC_1LG1RF_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2342_22 : ~halts (TM_from_str "1RB1RD_1LC1RF_---0LD_1LE1RG_1LA1LB_0RA0RA_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_---0RD_1RE1LG_1RA1RB_0LA0LA_0LF0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2342_23 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0LF_1LE0RE_1RA1LC_0LA1RG_0LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1LD0RF_1RE0LE_1LA1RC_0RA1LG_0RG0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2342_24 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LA1RG_---0RE_1LF1RA_1LB0LB_0RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_1RA1LG_---0LE_1RF1LA_1RB0RB_0LF1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
