(* CTL7D_5743.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5743) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5743_00 : ~halts (TM_from_str "1RB0RE_0RC0RA_0LD1RG_1LE0LD_0RA0LF_1RC0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_0RD1LG_1RE0RD_0LA0RF_1LC0RA_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5743_01 : ~halts (TM_from_str "1RB0RE_0RC0RE_1LD0RB_0LD1RA_1LF1RG_0LE1LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LE_1RD0LB_0RD1LA_1RF1LG_0RE1RD_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5743_02 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LB1RD_1LE1RC_0RC1LF_0LA0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RG_1RB1LD_1RE1LC_0LC1RF_0RA0LG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5743_03 : ~halts (TM_from_str "1RB0RE_1LC0LB_0LD1LB_1LE1LG_0RF---_0LA1RF_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_0RD1RB_1RE1RG_0LF---_0RA1LF_1RB0LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5743_04 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LD1LB_0RE0LF_---1RF_0RB1RA_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1RD1RB_0LE0RF_---1LF_0LB1LA_1LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5743_05 : ~halts (TM_from_str "1RB0RE_1LC1RA_---0LD_0RE1LF_1LA0RA_1LG0LC_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_---0RD_0LE1RF_1RA0LA_1RG0RC_1RE1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5743_06 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_0RA0LE_1LF0LG_0RB---_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_0LA0RE_1RF0RG_0LB---_0RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5743_07 : ~halts (TM_from_str "1RB0RE_1LC1RE_0RA1LD_0LC0LB_0RG1RF_1RC0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_0LA1RD_0RC0RB_0LG1LF_1LC0RG_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5743_08 : ~halts (TM_from_str "1RB0RE_1RC---_1LC1LD_0LD1RA_0RB0RF_0RE0RG_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RC1RD_0RD1LA_0LB0LF_0LE0LG_1RC0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5743_09 : ~halts (TM_from_str "1RB0RE_1RC0LG_1RD1RA_1LD1LE_1RF1LE_---0LC_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_1LD1LA_1RD1RE_1LF1RE_---0RC_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5743_10 : ~halts (TM_from_str "1RB0RE_1RC1LA_1LD0LC_0RA1LC_1RF1RA_1RA1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RA_1RD0RC_0LA1RC_1LF1LA_1LA1LG_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5743_11 : ~halts (TM_from_str "1RB0RF_0LC0RG_1LE0RD_1LB---_1LF1LD_1RA0RA_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LG_1RE0LD_1RB---_1RF1RD_1LA0LA_1LF0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5743_12 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LB0RD_1RC1RD_1LF1LG_0LB0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RE_1RB0LD_1LC1LD_1RF1RG_0RB0RF_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5743_13 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LA---_0LD1LE_0LE1RA_0RF0RG_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RD_1RA---_0RD1RE_0RE1LA_0LF0LG_1RA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5743_14 : ~halts (TM_from_str "1RB0RF_0RC1LE_1LD---_0LD1RA_1LF1LD_0RB0RG_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RE_1RD---_0RD1LA_1RF1RD_0LB0LG_1RC0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5743_15 : ~halts (TM_from_str "1RB0RF_0RC1RA_1LD1LE_0LE0LG_0RA0LC_0LB0RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LA_1RD1RE_0RE0RG_0LA0RC_0RB0LB_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5743_16 : ~halts (TM_from_str "1RB0RF_0RC1RD_1LA0RD_1LE0LD_1RA0LD_0RG---_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LD_1RA0LD_1RE0RD_1LA0RD_0LG---_1RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5743_17 : ~halts (TM_from_str "1RB0RF_1LB1LC_0LD0LD_0RE1LD_1RA1RF_1RG0RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_0RD0RD_0LE1RD_1LA1LF_1LG0LB_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5743_18 : ~halts (TM_from_str "1RB0RF_1LC0RB_1RD0LC_1LE1RA_1LC1LB_0RG0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_1LD0RC_1RE1LA_1RC1RB_0LG0LE_1RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5743_19 : ~halts (TM_from_str "1RB0RF_1LC1LA_1LE1LD_1LB0LD_1RB---_---0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RA_1RE1RD_1RB0RD_1LB---_---0LG_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5743_20 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LD0LC_0RE0LF_0RB0LG_1LE0RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RD0RC_0LE0RF_0LB0RG_1RE0LF_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5743_21 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RE0LD_0LE0LC_1RA0RF_0RG0RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0LE0RD_0RE0RC_1LA0LF_0LG0LF_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5743_22 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_1LC1LG_1LF---_1LA0RA_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE0RD_1RC1RG_1RF---_1RA0LA_0LG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5743_23 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_1LE1LG_1LF---_1LA0RA_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE0RD_1RE1RG_1RF---_1RA0LA_0RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5743_24 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RE0LD_0RE1LF_0RA---_0LG0LC_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LE0RD_0LE1RF_0LA---_0RG0RC_1LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
