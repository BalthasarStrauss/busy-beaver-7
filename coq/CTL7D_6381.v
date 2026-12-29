(* CTL7D_6381.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6381) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6381_00 : ~halts (TM_from_str "1RB0RD_1LC1RC_0LD1RA_1LE0RG_1LE0LF_1LA0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LC_0RD1LA_1RE0LG_1RE0RF_1RA0RE_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6381_01 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LF0LD_1LE0RC_1RA0RE_0LB0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1RF0RD_1RE0LC_1LA0LE_0RB0RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6381_02 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LD0LC_0RA1RF_1RA1LG_1RE0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RD0RC_0LA1LF_1LA1RG_1LE0RF_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6381_03 : ~halts (TM_from_str "1RB0RE_1LC1LG_0RA0LD_1LC0LF_1LD1RA_0LA---_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_0LA0RD_1RC0RF_1RD1LA_0RA---_1LE0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6381_04 : ~halts (TM_from_str "1RB0RF_1LC---_0LE0LD_1RC0LC_0RA1LE_1RG1RF_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RE0RD_1LC0RC_0LA1RE_1LG1LF_1RD1LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6381_05 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LF0LD_1LE1LG_1LB0RF_1LA0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RF0RD_1RE1RG_1RB0LF_1RA0LA_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6381_06 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RD0LD_1LE0LC_1LF0RB_1RA1RF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1LD0RD_1RE0RC_1RF0LB_1LA1LF_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6381_07 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LF0LD_0RE1LG_1RC---_0RA1LE_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LA_1RF0RD_0LE1RG_1LC---_0LA1RE_1LB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6381_08 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD---_0LD1RA_1LE0RF_0RG1LC_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1RD---_0RD1LA_1RE0LF_0LG1RC_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6381_09 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD---_0LD1RA_1LF1RF_1LF0RA_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1RD---_0RD1LA_1RF1LF_1RF0LA_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6381_10 : ~halts (TM_from_str "1RB0RG_1LC0RB_0LD1LA_0LE1LF_0RG1RC_0LA---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LB_0RD1RA_0RE1RF_0LG1LC_0RA---_0LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6381_11 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RD0LC_0LB0RE_1RF---_1LG1RE_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_0LD0RC_0RB0LE_1LF---_1RG1LE_1RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6381_12 : ~halts (TM_from_str "1RB0RG_1LC1RG_1RF0LD_1LE0LC_0LC1LA_0LA---_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LG_1LF0RD_1RE0RC_0RC1RA_0RA---_1LA0LC") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6381_13 : ~halts (TM_from_str "1RB0RG_1RC1RA_1RD1RD_1RE0LG_1LF1LE_0RA0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1LD1LD_1LE0RG_1RF1RE_0LA0RF_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6381_14 : ~halts (TM_from_str "1RB1LB_0LB1RC_1RD---_1RE1LF_1LE0RA_0RG0RF_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RB1LC_1LD---_1LE1RF_1RE0LA_0LG0LF_1LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6381_15 : ~halts (TM_from_str "1RB1LB_0RC1RD_1LD0LG_1LE0LF_1LA0LC_---0RG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LD_1RD0RG_1RE0RF_1RA0RC_---0LG_1LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6381_16 : ~halts (TM_from_str "1RB1LB_0RC1RG_1LD0RB_0LD0LE_1LF---_1LA0RF_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LG_1RD0LB_0RD0RE_1RF---_1RA0LF_1RG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6381_17 : ~halts (TM_from_str "1RB1LB_1LC0RE_0RE0LD_1LA0LF_1RB0RF_0RD1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_0LE0RD_1RA0RF_1LB0LF_0LD1RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6381_18 : ~halts (TM_from_str "1RB1LB_1LC0RE_1RA0LD_1LA1LG_1RB0RF_1RB1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_1LA0RD_1RA1RG_1LB0LF_1LB1RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6381_19 : ~halts (TM_from_str "1RB1LC_0LA0RE_1LD0RG_0RB0LE_1LA1LF_0LC---_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_1RD0LG_0LB0RE_1RA1RF_0RC---_1LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6381_20 : ~halts (TM_from_str "1RB1LC_0RC1RD_1LA0RE_1RC0LF_0RD0RE_1LF1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LD_1RA0LE_1LC0RF_0LD0LE_1RF1RG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6381_21 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0LG_1LE1RB_0RF0LF_0RC0LE_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1LD0RG_1RE1LB_0LF0RF_0LC0RE_1LC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6381_22 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LD0RG_0RB0LE_1LA1LF_0LC---_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RD0LG_0LB0RE_1RA1RF_0RC---_1LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6381_23 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LA0RG_1LE0LE_0RF0LB_1RC---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LC_1RA0LG_1RE0RE_0LF0RB_1LC---_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6381_24 : ~halts (TM_from_str "1RB1LD_0RC1RF_1RD0RC_1RE0LF_1LE0LA_0RG1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1LD0LC_1LE0RF_1RE0RA_0LG1RE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
