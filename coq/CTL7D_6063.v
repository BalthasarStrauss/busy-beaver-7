(* CTL7D_6063.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6063) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6063_00 : ~halts (TM_from_str "1RB0LC_1LC0LG_1LD1LB_1LE0RD_1RF0RD_1LG1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RG_1RD1RB_1RE0LD_1LF0LD_1RG1LE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6063_01 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LE0LD_0RB0RE_1RE0LF_1LG1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1RE0RD_0LB0LE_1LE0RF_1RG1LA_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6063_02 : ~halts (TM_from_str "1RB0LC_1LC0RE_0RB0LD_0LC0LF_1RA1RG_1LA0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0LB0RD_0RC0RF_1LA1LG_1RA0RC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6063_03 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RB1LD_0LE0LG_0LF---_1LG1RF_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0LB1RD_0RE0RG_0RF---_1RG1LF_1RA1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6063_04 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LG0LD_1LE1LF_1RC---_0RB1LA_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RG0RD_1RE1RF_1LC---_0LB1RA_1RF0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6063_05 : ~halts (TM_from_str "1RB0LC_1LC1LA_0RD0LB_1RG1RE_1LF0LE_---0RG_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RA_0LD0RB_1LG1LE_1RF0RE_---0LG_1RC1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6063_06 : ~halts (TM_from_str "1RB0LC_1LC1RA_0RA1LD_0LE1LG_1LF---_1RC0RC_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_0LA1RD_0RE1RG_1RF---_1LC0LC_0RF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6063_07 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LE1LD_0RD1LA_0LF---_1RG0RG_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1RE1RD_0LD1RA_0RF---_1LG0LG_0LF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6063_08 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RE1LD_1LE1LA_0LB0RF_0RG0RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1LE1RD_1RE1RA_0RB0LF_0LG0LF_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6063_09 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LA0LD_0LE0LG_0RE0RB_0RB0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RA0RD_0RE0RG_0LE0LB_0LB0LA_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6063_10 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1RA_0LE0LD_1LF0LG_1RE1LD_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_0LD1LA_0RE0RD_1RF0RG_1LE1RD_0LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6063_11 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RA_0RE0LE_0LA1RF_0RF1RG_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD0LA_0LE0RE_0RA1LF_0LF1LG_1RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6063_12 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD0RA_1RA0LE_---0LF_1LG1RD_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LA_1RD0LA_1LA0RE_---0RF_1RG1LD_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6063_13 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD1LC_0RF1LE_0LA1LF_0LG0RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LA_1RD1RC_0LF1RE_0RA1RF_0RG0LB_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6063_14 : ~halts (TM_from_str "1RB0LC_1RC1RB_1LD0RA_1LE1LC_0RF1LG_---0RC_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LB_1RD0LA_1RE1RC_0LF1RG_---0LC_1RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6063_15 : ~halts (TM_from_str "1RB0LD_0LC1RA_---1LA_0RF1LE_1LF1LD_0LG1RG_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_---1RA_0LF1RE_1RF1RD_0RG1LG_1LB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6063_16 : ~halts (TM_from_str "1RB0LD_0RC0LD_1LD0RF_0LE0RE_1RG1LF_0LA1LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RD_1RD0LF_0RE0LE_1LG1RF_0RA1RB_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6063_17 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LC1RA_1LA1LD_1RC0LF_0LG0RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RC1LA_1RA1RD_1LC0RF_0RG0LE_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6063_18 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RC_1LE1LG_1LB0LF_0RB---_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LC_1RE1RG_1RB0RF_0LB---_0RC1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6063_19 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RF_0LE0RA_1RA1LF_0LA1LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LF_0RE0LA_1LA1RF_0RA1RB_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6063_20 : ~halts (TM_from_str "1RB0LD_1LB0RC_0RD1RC_1LE1LF_1RD0RG_1LD1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB0LC_0LD1LC_1RE1RF_1LD0LG_1RD1RA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6063_21 : ~halts (TM_from_str "1RB0LD_1LC0RA_1LA1LD_1LE---_1RF0LF_1LG1RG_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1RA1RD_1RE---_1LF0RF_1RG1LG_0LF0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6063_22 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LG1LD_0LE1RD_0RA1LB_0RA1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0RG1RD_0RE1LD_0LA1RB_0LA1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6063_23 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LE0RA_1LE0LG_1LF0RC_0RB1LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1RE0LA_1RE0RG_1RF0LC_0LB1RA_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6063_24 : ~halts (TM_from_str "1RB0LD_1LC0RG_---1LD_1LE0LA_1LF0LB_0RG1LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_---1RD_1RE0RA_1RF0RB_0LG1RG_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
