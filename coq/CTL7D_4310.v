(* CTL7D_4310.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4310) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4310_00 : ~halts (TM_from_str "1RB1LE_0RC1RA_0LD1RC_1LA0LG_0RE1LF_0LC---_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LA_0RD1LC_1RA0RG_0LE1RF_0RC---_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4310_01 : ~halts (TM_from_str "1RB1LE_0RC1RB_0LD1RA_1LE1LD_1RG1LF_1LA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_0RD1LA_1RE1RD_1LG1RF_1RA0RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4310_02 : ~halts (TM_from_str "1RB1LE_0RC1RB_1RD1RC_1RE0RG_1LF0LE_1LA0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1LD1LC_1LE0LG_1RF0RE_1RA0LA_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4310_03 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD0LF_0LE1RA_0LG1LA_0LD0RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD0RF_0RE1LA_0RG1RA_0RD0LD_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4310_04 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1RB_0LA---_0LB1LG_1LA1RC_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD1LB_0RA---_0RB1RG_1RA1LC_0RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4310_05 : ~halts (TM_from_str "1RB1LE_1LC0LF_0RA1LD_1LE---_1RF1RB_1LB0RG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RF_0LA1RD_1RE---_1LF1LB_1RB0LG_1RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4310_06 : ~halts (TM_from_str "1RB1LE_1LC0RD_0RD0LC_1LA1RD_1LF0LA_---0LG_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0LD0RC_1RA1LD_1RF0RA_---0RG_1RA1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4310_07 : ~halts (TM_from_str "1RB1LE_1LC0RF_0RG0LD_0LE0LC_1LA1LB_1RA1RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_0LG0RD_0RE0RC_1RA1RB_1LA1LB_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4310_08 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LA1RD_0LG0LA_0LC1LD_1LA1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1RA1LD_0RG0RA_0RC1RD_1RA1LF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4310_09 : ~halts (TM_from_str "1RB1LE_1LC1RE_1RF1LD_1RA1LF_0RF0LB_0LG0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LE_1LF1RD_1LA1RF_0LF0RB_0RG0LC_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4310_10 : ~halts (TM_from_str "1RB1LE_1RC---_1LD0RF_1LE0LE_1RG1LF_0LA0RG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD0LF_1RE0RE_1LG1RF_0RA0LG_0LA1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4310_11 : ~halts (TM_from_str "1RB1LE_1RC0LA_0LD0RD_---1RE_1RF0LG_1RG0RA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_0RD0LD_---1LE_1LF0RG_1LG0LA_1RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4310_12 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD0RG_1LA1LD_1RF0LD_---0RA_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_0LD0LG_1RA1RD_1LF0RD_---0LA_0LD1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4310_13 : ~halts (TM_from_str "1RB1LE_1RC0LA_0RD0RG_1LA1LD_1RF0LD_---0RA_1LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RA_0LD0LG_1RA1RD_1LF0RD_---0LA_1RE1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4310_14 : ~halts (TM_from_str "1RB1LE_1RC0RB_1LD1RC_1RF1LE_1LD0LA_---0RG_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LB_1RD1LC_1LF1RE_1RD0RA_---0LG_0LB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4310_15 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0RF_---0LA_1LA0LG_1LG1RB_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD0LF_---0RA_1RA0RG_1RG1LB_0RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4310_16 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0RA_1LA0RB_0LF0LC_1LC0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD0LA_1RA0LB_0RF0RC_1RC0RG_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4310_17 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0RE_1LA1LD_1RG0LD_1LE0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD0LE_1RA1RD_1LG0RD_1RE0RD_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4310_18 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD1RA_1LE0LD_0LF0LA_1LG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD1LA_1RE0RD_0RF0RA_1RG0RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4310_19 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LB0RF_1RA0LB_1RG1LB_0LA0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RD_1RB0LF_1LA0RB_1LG1RB_0RA0LA_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4310_20 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0RE_1LA1LD_1RG0LD_0RA1LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1LD0LE_1RA1RD_1LG0RD_0LA1RC_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4310_21 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0RE_1LA1LD_1RG0LD_0RA1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1LD0LE_1RA1RD_1LG0RD_0LA1RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4310_22 : ~halts (TM_from_str "1RB1LE_1RC1RF_1RD0RE_1LA1LD_1RG0LD_1LG1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_1LD0LE_1RA1RD_1LG0RD_1RG1RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4310_23 : ~halts (TM_from_str "1RB1LF_0LC0RG_1LD1LC_1RE0LE_1RB1LF_1RG0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LG_1RD1RC_1LE0RE_1LB1RF_1LG0RD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4310_24 : ~halts (TM_from_str "1RB1LF_0LC1LG_---1RD_0RE0RG_1RF1RE_1LA0LA_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RG_---1LD_0LE0LG_1LF1LE_1RA0RA_1RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
