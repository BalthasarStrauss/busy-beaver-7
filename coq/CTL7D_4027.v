(* CTL7D_4027.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4027) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4027_00 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RB_1LE0LG_1RF0LF_1RA1LD_0LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LB_1RE0RG_1LF0RF_1LA1RD_0RF0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4027_01 : ~halts (TM_from_str "1RB0LA_0LB0RC_1LD1RE_1LA1LB_1RF1RD_1LC1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RB0LC_1RD1LE_1RA1RB_1LF1LD_1RC1LG_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4027_02 : ~halts (TM_from_str "1RB0LA_0LC0RD_0LE1LA_0RC1RA_1LE0LF_1LG---_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LD_0RE1RA_0LC1LA_1RE0RF_1RG---_1RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4027_03 : ~halts (TM_from_str "1RB0LA_0RC0LE_1RD1RA_1LB1RG_1LF0LD_---0LB_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RE_1LD1LA_1RB1LG_1RF0RD_---0RB_1LD0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4027_04 : ~halts (TM_from_str "1RB0LA_0RC0RD_0RD0LC_1LE0RA_0LF---_1LG0LE_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LD_0LD0RC_1RE0LA_0RF---_1RG0RE_0RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4027_05 : ~halts (TM_from_str "1RB0LA_0RC1RE_0RD0LE_1LA1RC_1RD0LF_1LG1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LE_0LD0RE_1RA1LC_1LD0RF_1RG1RA_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4027_06 : ~halts (TM_from_str "1RB0LA_1LC0LF_1RF1LD_0LE0LC_0RF0LB_1RG1RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_1LF1RD_0RE0RC_0LF0RB_1LG1LA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4027_07 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LA0LC_1RE1RG_0RF1RB_0LB1RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1RA0RC_1LE1LG_0LF1LB_0RB1LB_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4027_08 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LE0LD_0LC0LE_0RF1RG_1LA1RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RE0RD_0RC0RE_0LF1LG_1RA1LF_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4027_09 : ~halts (TM_from_str "1RB0LA_1LC1RB_1RE0LD_0LE0LG_1RE0RF_1RA---_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LB_1LE0RD_0RE0RG_1LE0LF_1LA---_0RB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4027_10 : ~halts (TM_from_str "1RB0LA_1LC1RG_0RA0LD_1LE---_0LF0RC_0RA0LC_0RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LG_0LA0RD_1RE---_0RF0LC_0LA0RC_0LF1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4027_11 : ~halts (TM_from_str "1RB0LA_1RC0RF_1LD1RA_1LE0LD_0LF1LG_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LF_1RD1LA_1RE0RD_0RF1RG_1LA0RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4027_12 : ~halts (TM_from_str "1RB0LA_1RC1LD_1RD1LE_1LC0RF_0RB0LC_1RG1RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RD_1LD1RE_1RC0LF_0LB0RC_1LG1LA_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4027_13 : ~halts (TM_from_str "1RB0LA_1RC1RA_1RD0RC_0RE0LG_0LF0RG_1LF1LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LA_1LD0LC_0LE0RG_0RF0LG_1RF1RA_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4027_14 : ~halts (TM_from_str "1RB0LA_1RC1RA_1RD0RC_1RE0LB_1LE0LF_---1LG_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LA_1LD0LC_1LE0RB_1RE0RF_---1RG_0RD0RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4027_15 : ~halts (TM_from_str "1RB0LA_1RC1RA_1RD0RC_1RE1RB_1LE0LF_---1LG_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LA_1LD0LC_1LE1LB_1RE0RF_---1RG_0RD0RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4027_16 : ~halts (TM_from_str "1RB0LA_1RC1RA_1RD0RG_0LE1LF_0RA1LA_---0LD_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LA_1LD0LG_0RE1RF_0LA1RA_---0RD_1RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4027_17 : ~halts (TM_from_str "1RB0LA_1RC1RC_1LD0RG_1LF1LE_0LD0LB_1RG---_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LC_1RD0LG_1RF1RE_0RD0RB_1LG---_1RB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4027_18 : ~halts (TM_from_str "1RB0LA_1RC1RD_0LD0RD_1LA0RE_1LF1RD_0LE1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_0RD0LD_1RA0LE_1RF1LD_0RE1RG_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4027_19 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LD1LB_1RE---_0RG1LF_0RA1LE_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LF_1RD1RB_1LE---_0LG1RF_0LA1RE_0LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4027_20 : ~halts (TM_from_str "1RB0LB_0RC0LA_0LD---_1LE0LE_1RF1RE_1LA0RG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RA_0RD---_1RE0RE_1LF1LE_1RA0LG_1LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4027_21 : ~halts (TM_from_str "1RB0LB_0RC0RD_1LD0LE_0LA0RB_1LE1LF_0LG---_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LD_1RD0RE_0RA0LB_1RE1RF_0RG---_0LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4027_22 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD0RF_1LE---_1RF1RF_0LA1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD0LF_1RE---_1LF1LF_0RA1RF_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4027_23 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RB_1RE0LB_0LA1LF_0LD1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD1LB_1LE0RB_0RA1RF_0RD1RE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4027_24 : ~halts (TM_from_str "1RB0LB_0RC1RE_1LD0LA_0RB1LE_1LF0RB_0LG1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LE_1RD0RA_0LB1RE_1RF0LB_0RG1RC_0LA---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
