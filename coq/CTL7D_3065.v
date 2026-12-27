(* CTL7D_3065.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3065) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3065_00 : ~halts (TM_from_str "1RB0LB_0RC0LG_0RD1LG_1LE0RF_0LF1LD_0LA1RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_0LD1RG_1RE0LF_0RF1RD_0RA1LD_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3065_01 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LA---_1RE1RG_1LA0LF_1LE1LF_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LD_1RA---_1LE1LG_1RA0RF_1RE1RF_0RG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3065_02 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LC1LD_1LE---_0RF0LF_1LD1RG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1RC1RD_1RE---_0LF0RF_1RD1LG_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3065_03 : ~halts (TM_from_str "1RB0LB_1LC0LE_0RD0LC_1RA1RF_1LA1RE_0RG---_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RE_0LD0RC_1LA1LF_1RA1LE_0LG---_1LC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3065_04 : ~halts (TM_from_str "1RB0LB_1LC0RC_1RD0LD_1RE0LC_1RF0LE_1RA0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LC_1LD0RD_1LE0RC_1LF0RE_1LA0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3065_05 : ~halts (TM_from_str "1RB0LB_1LC0RC_1RF0LD_1LE1LG_0LC1LB_0RB0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LC_1LF0RD_1RE1RG_0RC1RB_0LB0LA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3065_06 : ~halts (TM_from_str "1RB0LB_1LC1LB_0RD1LA_---1LE_1RF0RA_1RG0RE_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RB_0LD1RA_---1RE_1LF0LA_1LG0LE_1RB1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3065_07 : ~halts (TM_from_str "1RB0LB_1LC1LB_1RD1LA_1RF0RE_1RD0RA_0LE0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RB_1LD1RA_1LF0LE_1LD0LA_0RE0LG_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3065_08 : ~halts (TM_from_str "1RB0LB_1LC1LG_0RD0LC_1RE0RF_1RA1RF_1RD---_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RG_0LD0RC_1LE0LF_1LA1LF_1LD---_0RB0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3065_09 : ~halts (TM_from_str "1RB0LB_1LC1LG_1LA1LD_0LE---_0RF0RG_1LE0RG_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RG_1RA1RD_0RE---_0LF0LG_1RE0LG_1RB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3065_10 : ~halts (TM_from_str "1RB0LB_1LC1LG_1LD0LB_0RE1RD_1LF1RE_1LC0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RG_1RD0RB_0LE1LD_1RF1LE_1RC0RD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3065_11 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RA0LD_1LA0LE_1RD0RF_1RG---_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1LA0RD_1RA0RE_1LD0LF_1LG---_0LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3065_12 : ~halts (TM_from_str "1RB0LB_1LC1RF_---1LD_1LE0LG_1LA1RA_0LC0RD_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_---1RD_1RE0RG_1RA1LA_0RC0LD_1RG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3065_13 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD0RE_0LA1LC_1RF0LC_1LA1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_1RD0LE_0RA1RC_1LF0RC_1RA1LB_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3065_14 : ~halts (TM_from_str "1RB0LB_1RC0LG_1RD---_1RE0RB_1LF0LA_0LB1LF_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_1LD---_1LE0LB_1RF0RA_0RB1RF_1LC1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3065_15 : ~halts (TM_from_str "1RB0LB_1RC0RC_1LD1RE_1RG1LA_1LB0RF_1RD0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LC_1RD1LE_1LG1RA_1RB0LF_1LD0RA_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3065_16 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD---_1LF1LE_1RB0LD_0RG0RE_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD---_1RF1RE_1LB0RD_0LG0LE_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3065_17 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD1RD_1RE0LE_1LF0LD_1RE0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD1LD_1LE0RE_1RF0RD_1LE0RA_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3065_18 : ~halts (TM_from_str "1RB0LB_1RC1LB_0LA1LD_1LA1RE_0RD1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_0RA1RD_1RA1LE_0LD1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3065_19 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LD1LC_0LE0LA_1RF---_1RG1LF_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RD_1RD1RC_0RE0RA_1LF---_1LG1RF_0RC0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3065_20 : ~halts (TM_from_str "1RB0LB_1RC1RF_0RD1RA_1LE0RC_1LA0LF_0LG1LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LF_0LD1LA_1RE0LC_1RA0RF_0RG1RD_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3065_21 : ~halts (TM_from_str "1RB0LC_0LA0LF_1RD0RB_0RE0RC_1LF---_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0RF_1LD0LB_0LE0LC_1RF---_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3065_22 : ~halts (TM_from_str "1RB0LC_0LC0LA_1LD1LB_1RE1LG_0RA1RF_0RE---_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0RA_1RD1RB_1LE1RG_0LA1LF_0LE---_0RB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3065_23 : ~halts (TM_from_str "1RB0LC_0LC0RE_0LD0LD_1LA1RG_1RF---_0RG0RA_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LE_0RD0RD_1RA1LG_1LF---_0LG0LA_1RC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3065_24 : ~halts (TM_from_str "1RB0LC_0LC0RF_0LE1LD_1LB---_1LA0RA_0RA1RG_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LF_0RE1RD_1RB---_1RA0LA_0LA1LG_1LE0LC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
