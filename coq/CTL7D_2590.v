(* CTL7D_2590.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2590) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2590_00 : ~halts (TM_from_str "1RB---_0LC0LD_1RD1LC_0RE1LB_1RF0RB_1RG1RF_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_1LD1RC_0LE1RB_1LF0LB_1LG1LF_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2590_01 : ~halts (TM_from_str "1RB---_0LC0LD_1RF0RD_1LA0LE_1LB1LC_0RG0RF_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RD_1LF0LD_1RA0RE_1RB1RC_0LG0LF_1RE0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2590_02 : ~halts (TM_from_str "1RB---_0LC0RE_1RF1LD_0LE0LD_1LA0RB_0RG1RB_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1LF1RD_0RE0RD_1RA0LB_0LG1LB_1RC1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2590_03 : ~halts (TM_from_str "1RB---_0LC1LB_1LD1LC_0RE0LB_0RF1RE_1RA1RG_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_1RD1RC_0LE0RB_0LF1LE_1LA1LG_0RD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2590_04 : ~halts (TM_from_str "1RB---_0LC1LB_1RE1LD_0LB1LE_1RF0LC_1RG0RE_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_1LE1RD_0RB1RE_1LF0RC_1LG0LE_1LA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2590_05 : ~halts (TM_from_str "1RB---_0LC1LF_1RA1LD_1RE0LD_1RC1RD_1RG0LB_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RF_1LA1RD_1LE0RD_1LC1LD_1LG0RB_0RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2590_06 : ~halts (TM_from_str "1RB---_0LC1RE_1LF1RD_1RE0RF_1RC0RA_1RD0LG_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_1RF1LD_1LE0LF_1LC0LA_1LD0RG_0LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2590_07 : ~halts (TM_from_str "1RB---_0RC0LB_0LD1RE_1LB0LE_1RE0RF_1RD1RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_0RD1LE_1RB0RE_1LE0LF_1LD1LG_1RD1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2590_08 : ~halts (TM_from_str "1RB---_0RC0LD_0RD0RF_1LD0LE_0LA1RF_0RG0RB_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_0LD0LF_1RD0RE_0RA1LF_0LG0LB_0LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2590_09 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0LA_1LE0RB_1LF1LD_1LB1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD0RA_1RE0LB_1RF1RD_1RB1RG_0RD---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2590_10 : ~halts (TM_from_str "1RB---_0RC0LE_1LD0RA_1LE1LF_1RD0LB_1RB1RG_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_1RD0LA_1RE1RF_1LD0RB_1LB1LG_0LD0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2590_11 : ~halts (TM_from_str "1RB---_0RC0LF_0LD0RA_1RE0LG_1RF1RB_1LB1LD_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0RD0LA_1LE0RG_1LF1LB_1RB1RD_0RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2590_12 : ~halts (TM_from_str "1RB---_0RC0LF_0RD0RF_1LD0LE_0LA1RA_1RG0RB_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_0LD0LF_1RD0RE_0RA1LA_1LG0LB_0RG1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2590_13 : ~halts (TM_from_str "1RB---_0RC0LG_0RD0RG_1LD0LE_0LA1RF_0RF0RC_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD0LG_1RD0RE_0RA1LF_0LF0LC_1RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2590_14 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RG_0LE0RC_0LF0LC_1RF0RA_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LG_0RE0LC_0RF0RC_1LF0LA_0RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2590_15 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0RG_1LE1RG_1LA0LF_1LD0LF_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0LG_1RE1LG_1RA0RF_1RD0RF_1LC1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2590_16 : ~halts (TM_from_str "1RB---_0RC0RB_0RD1RA_0LE0LD_1RF0LA_0LG1RD_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD1LA_0RE0RD_1LF0RA_0RG1LD_0LA1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2590_17 : ~halts (TM_from_str "1RB---_0RC0RB_1RD1LA_1LE1RG_1LF0LE_1RG0LF_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1LD1RA_1RE1LG_1RF0RE_1LG0RF_1LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2590_18 : ~halts (TM_from_str "1RB---_0RC0RE_1RD0LE_1LE0LG_0RA0LF_1LG0LC_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1LD0RE_1RE0RG_0LA0RF_1RG0RC_0RE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2590_19 : ~halts (TM_from_str "1RB---_0RC1RA_1RD0LF_1RE0LB_1LC0LG_0LB0LE_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD0RF_1LE0RB_1RC0RG_0RB0RE_1LC1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2590_20 : ~halts (TM_from_str "1RB---_0RC1RD_0RD1RA_1LE1RG_1RF1LF_1RB0LE_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_0LD1LA_1RE1LG_1LF1RF_1LB0RE_1LE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2590_21 : ~halts (TM_from_str "1RB---_0RC1RD_1LA0LG_1RE0LF_1LD0RB_0LC1LF_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RA0RG_1LE0RF_1RD0LB_0RC1RF_1RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2590_22 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RA_1LB0LG_1LF0LF_0RB0LD_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD1LA_1RB0RG_1RF0RF_0LB0RD_0RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2590_23 : ~halts (TM_from_str "1RB---_0RC1RF_1LD1RB_1LE1LF_0RC1LC_1RG0LD_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1RD1LB_1RE1RF_0LC1RC_1LG0RD_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2590_24 : ~halts (TM_from_str "1RB---_0RC1RG_0RD0LF_0RE1RE_1LC0LC_1RA1LC_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_0LD0RF_0LE1LE_1RC0RC_1LA1RC_1LE1LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
