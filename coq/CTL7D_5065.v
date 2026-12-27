(* CTL7D_5065.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5065) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5065_00 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_1RF1RG_1RG1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_1LF1LG_1LG1RA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5065_01 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LD1LC_1LE1LC_0RF1LB_---1RE_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_0RD1RC_1RE1RC_0LF1RB_---1LE_1RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5065_02 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LD1LD_1RE0LC_1RF0LD_1RA---_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_0RD1RD_1LE0RC_1LF0RD_1LA---_0RE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5065_03 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RA1LB_---0RE_1RF0LE_0LG0LC_1RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_1LA1RB_---0LE_1LF0RE_0RG0RC_1LF1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5065_04 : ~halts (TM_from_str "1RB0RD_1LC1RA_0LE0LD_1LB1RE_1LF0LC_1LG0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_0RE0RD_1RB1LE_1RF0RC_1RG0LB_0LA---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5065_05 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RG0LD_1LE1LB_1RF1RA_1LC0RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1LG0RD_1RE1RB_1LF1LA_1RC0LE_---0RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5065_06 : ~halts (TM_from_str "1RB0RD_1RC---_0LD1RG_1LF1LE_1RF0LC_0LB0RG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_0RD1LG_1RF1RE_1LF0RC_0RB0LG_0LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5065_07 : ~halts (TM_from_str "1RB0RD_1RC0LE_0LA0RB_1LC---_1RF1LE_1RB0LG_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RE_0RA0LB_1RC---_1LF1RE_1LB0RG_0RD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5065_08 : ~halts (TM_from_str "1RB0RD_1RC0RG_0LD0LC_1RE1LD_0RF0LC_1LA---_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_0RD0RC_1LE1RD_0LF0RC_1RA---_1LA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5065_09 : ~halts (TM_from_str "1RB0RD_1RC0RG_0LD1LC_1LE1LC_0RF1LB_---1RE_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_0RD1RC_1RE1RC_0LF1RB_---1LE_0RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5065_10 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD0RA_0LA0LE_1LG0LF_0LG---_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD0LA_0RA0RE_1RG0RF_0RG---_1LC1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5065_11 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD1LE_1RA0LC_0LF0RE_1LG0LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD1RE_1LA0RC_0RF0LE_1RG0RB_1RD---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5065_12 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD1RF_1RA0LE_1LD0LD_1RG---_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD1LF_1LA0RE_1RD0RD_1LG---_1LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5065_13 : ~halts (TM_from_str "1RB0RD_1RC1LD_1LB0RF_1LB0LE_0LB---_0RA0RG_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RD_1RB0LF_1RB0RE_0RB---_0LA0LG_0LE1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5065_14 : ~halts (TM_from_str "1RB0RD_1RC1LE_0LD1RA_---0LE_1LB1RF_0RG0LD_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RE_0RD1LA_---0RE_1RB1LF_0LG0RD_1LE0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5065_15 : ~halts (TM_from_str "1RB0RE_0LB0RC_1LD1LE_1LE1RC_1RF0LC_0RG0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB0LC_1RD1RE_1RE1LC_1LF0RC_0LG0LA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5065_16 : ~halts (TM_from_str "1RB0RE_0LC0RA_1RD1LC_---1RA_1RF0LB_0RG0LA_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LA_1LD1RC_---1LA_1LF0RB_0LG0RA_1RB0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5065_17 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LA1RD_1LE1RG_---1LB_1LG1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RA1LD_1RE1LG_---1RB_1RG1LA_1RG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5065_18 : ~halts (TM_from_str "1RB0RE_0LC1LC_1LD1LC_1RA0LB_0RG1RF_1RB0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RC_1RD1RC_1LA0RB_0LG1LF_1LB0LD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5065_19 : ~halts (TM_from_str "1RB0RE_0LC1LC_1LD1LC_1RA0LB_1RG1RF_1RB0RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RC_1RD1RC_1LA0RB_1LG1LF_1LB0LD_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5065_20 : ~halts (TM_from_str "1RB0RE_0LC1RB_1LD1LC_1RA0LB_0RG1RF_1LC0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LB_1RD1RC_1LA0RB_0LG1LF_1RC0LD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5065_21 : ~halts (TM_from_str "1RB0RE_0RC---_0RD1RA_1LE0RE_1LF0LG_0LA0RG_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_0LD1LA_1RE0LE_1RF0RG_0RA0LG_1RG0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5065_22 : ~halts (TM_from_str "1RB0RE_0RC---_0RD1RA_1LE0RE_1LF1LG_0LA0RG_1RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_0LD1LA_1RE0LE_1RF1RG_0RA0LG_1LG0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5065_23 : ~halts (TM_from_str "1RB0RE_0RC---_0RD1RA_1LE1RF_1LF0LG_0LA0RG_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_0LD1LA_1RE1LF_1RF0RG_0RA0LG_1RG0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5065_24 : ~halts (TM_from_str "1RB0RE_0RC---_0RD1RA_1LE1RF_1LF1LG_0LA0RG_1RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_0LD1LA_1RE1LF_1RF1RG_0RA0LG_1LG0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
