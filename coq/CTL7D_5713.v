(* CTL7D_5713.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5713) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5713_00 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LF1LD_0LE0LG_0RF---_1RG0LD_0RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0RF1RD_0RE0RG_0LF---_1LG0RD_0LG1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5713_01 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LG1LD_0RE1LA_---1RF_1LD0RB_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0RG1RD_0LE1RA_---1LF_1RD0LB_1LB0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5713_02 : ~halts (TM_from_str "1RB0LC_1LC1RB_0RD1LA_0LE0RF_1LB---_1RG0RG_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0LD1RA_0RE0LF_1RB---_1LG0LG_1LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5713_03 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LD1LA_1LE0RB_1RF1LG_1RD0RF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1RD1RA_1RE0LB_1LF1RG_1LD0LF_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5713_04 : ~halts (TM_from_str "1RB0LC_1RC---_1LD1LG_0RE0RA_1RF1RD_1LA1RE_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD1RG_0LE0LA_1LF1LD_1RA1LE_0LG0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5713_05 : ~halts (TM_from_str "1RB0LC_1RC0RF_0RD0LG_1LE---_0RF1LA_1RG1RF_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0LD0RG_1RE---_0LF1RA_1LG1LF_1LD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5713_06 : ~halts (TM_from_str "1RB0LC_1RC1RA_0RD1LC_0LE1LG_1LF---_1RF0LD_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LA_0LD1RC_0RE1RG_1RF---_1LF0RD_0LB1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5713_07 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD0RD_0LF0LE_0RB0RC_1RA1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LA_1RD0LD_0RF0RE_0LB0LC_1LA1RG_---0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5713_08 : ~halts (TM_from_str "1RB0LC_1RC1RA_1RD1LF_1RE0LG_1LF1RG_1LD1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LA_1LD1RF_1LE0RG_1RF1LG_1RD1RC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5713_09 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA0LB_1RE1RG_1LC0RF_0RD0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LD_1RA0RB_1LE1LG_1RC0LF_0LD0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5713_10 : ~halts (TM_from_str "1RB0LD_0LC1RA_0RG1LA_0RA1LE_0LF1LC_0LG---_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LA_0LG1RA_0LA1RE_0RF1RC_0RG---_1LC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5713_11 : ~halts (TM_from_str "1RB0LD_0RC0LE_1LD0LA_1LA1LF_---0RA_0RA1LG_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RE_1RD0RA_1RA1RF_---0LA_0LA1RG_0LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5713_12 : ~halts (TM_from_str "1RB0LD_0RC0LF_0RD1RD_1LE1LF_0LA0LB_1LB0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RF_0LD1LD_1RE1RF_0RA0RB_1RB0LG_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5713_13 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD1LA_1LE0LB_1RF0LC_1LC1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD1RA_1RE0RB_1LF0RC_1RC1LG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5713_14 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD0RG_1LE1LC_---1LF_1LA1RG_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD0LG_1RE1RC_---1RF_1RA1LG_0RB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5713_15 : ~halts (TM_from_str "1RB0LD_1LB0RC_0RD1RC_1LE1LF_1LA0RG_1LD1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB0LC_0LD1LC_1RE1RF_1RA0LG_1RD1RA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5713_16 : ~halts (TM_from_str "1RB0LD_1LC0LA_1LD0RC_1RE0LF_0LE1RC_0LG1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RA_1RD0LC_1LE0RF_0RE1LC_0RG1RB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5713_17 : ~halts (TM_from_str "1RB0LD_1LC0RA_0LE1LD_1RE0LF_1RA1LF_1RG0LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_0RE1RD_1LE0RF_1LA1RF_1LG0RB_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5713_18 : ~halts (TM_from_str "1RB0LD_1LC0RA_0LE1LD_1RE0LG_1RA1LF_---0LB_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_0RE1RD_1LE0RG_1LA1RF_---0RB_1LG0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5713_19 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RA0LB_1LE1RA_---1LF_1LG1RA_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1LA0RB_1RE1LA_---1RF_1RG1LA_1RC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5713_20 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RA0LB_1LE1RA_---1LF_1LG1RG_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1LA0RB_1RE1LA_---1RF_1RG1LG_0RC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5713_21 : ~halts (TM_from_str "1RB0LD_1LC0RB_1RG1LD_1LE---_1LF0RA_0LC0RB_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LB_1LG1RD_1RE---_1RF0LA_0RC0LB_0LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5713_22 : ~halts (TM_from_str "1RB0LD_1LC1LD_1RC0RD_---0RE_1LF1RE_1LA1LG_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RD_1LC0LD_---0LE_1RF1LE_1RA1RG_1RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5713_23 : ~halts (TM_from_str "1RB0LD_1LC1RB_0LG1LA_0RD1LE_0LF1LC_0RB---_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0RG1RA_0LD1RE_0RF1RC_0LB---_1LF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5713_24 : ~halts (TM_from_str "1RB0LD_1LC1RE_0LA0LD_1LA0LF_0RB1RF_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_0RA0RD_1RA0RF_0LB1LF_0LG0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
