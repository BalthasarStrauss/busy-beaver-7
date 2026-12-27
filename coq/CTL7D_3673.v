(* CTL7D_3673.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3673) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3673_00 : ~halts (TM_from_str "1RB1LB_0LC0RE_0LD1RD_1LD1LA_1RG0RF_1LB1RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0LE_0RD1LD_1RD1RA_1LG0LF_1RB1LA_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3673_01 : ~halts (TM_from_str "1RB1LB_0LC1LA_1RD1LB_0RE0RF_1RA1RD_0RG0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RA_1LD1RB_0LE0LF_1LA1LD_0LG0LA_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3673_02 : ~halts (TM_from_str "1RB1LB_0LC1RD_---1LD_1RE0LF_0RD1RA_0LD1LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LD_---1RD_1LE0RF_0LD1LA_0RD1RG_0RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3673_03 : ~halts (TM_from_str "1RB1LB_0RC1LG_0RD0LA_1RE1LA_1RF1RC_0LG---_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RG_0LD0RA_1LE1RA_1LF1LC_0RG---_0LE1RD") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3673_04 : ~halts (TM_from_str "1RB1LB_1LA1RC_0RF0RD_1LF0LE_1LD1LA_0RA1LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA1LC_0LF0LD_1RF0RE_1RD1RA_0LA1RG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3673_05 : ~halts (TM_from_str "1RB1LB_1LC1LC_1LG0LD_1LE0LB_1RF1LE_1LA0RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RC_1RG0RD_1RE0RB_1LF1RE_1RA0LE_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3673_06 : ~halts (TM_from_str "1RB1LB_1LC1LD_0RB0LD_1LE0LG_1RF1LE_1LA0RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RD_0LB0RD_1RE0RG_1LF1RE_1RA0LE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3673_07 : ~halts (TM_from_str "1RB1LB_1LC1RC_1RE1LD_1LA0LA_1LC0RF_---0RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LC_1LE1RD_1RA0RA_1RC0LF_---0LG_0LA1LB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3673_08 : ~halts (TM_from_str "1RB1LB_1LC1RD_1LG1LD_0RB1LE_---0LF_1RD0LD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LD_1RG1RD_0LB1RE_---0RF_1LD0RD_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3673_09 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LD1LD_0RA0LC_1LA0RF_0RG0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_0RD1RD_0LA0RC_1RA0LF_0LG0RD_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3673_10 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LD1LD_0RA0LC_1LE0RF_0RG1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_0RD1RD_0LA0RC_1RE0LF_0LG1LB_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3673_11 : ~halts (TM_from_str "1RB1LB_1LC1RE_1LD0LC_1LE0LD_1RA1RF_0RD1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_1RD0RC_1RE0RD_1LA1LF_0LD1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3673_12 : ~halts (TM_from_str "1RB1LB_1LC1RE_1LD0LD_1RA0LC_0RF0RD_1LD1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_1RD0RD_1LA0RC_0LF0LD_1RD1LG_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3673_13 : ~halts (TM_from_str "1RB1LB_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA1LG_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3673_14 : ~halts (TM_from_str "1RB1LB_1RC0LC_0LD0RA_---1LE_1LG0LF_0LB0LF_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RC_0RD0LA_---1RE_1RG0RF_0RB0RF_0LA0LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3673_15 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LB0RF_1LB1LE_0RB0LG_0RE0LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RD_1RB0LF_1RB1RE_0LB0RG_0LE0RB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3673_16 : ~halts (TM_from_str "1RB1LB_1RC0LE_0RD0RA_1LE0RD_0LA0LF_0LG0LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_0LD0LA_1RE0LD_0RA0RF_0RG0RD_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3673_17 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD0RF_1LE0LB_1LB1LD_0RA1RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD0LF_1RE0RB_1RB1RD_0LA1LG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3673_18 : ~halts (TM_from_str "1RB1LB_1RC1LE_0RD1RD_1LA0LG_1LF0LA_0RG0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RE_0LD1LD_1RA0RG_1RF0RA_0LG0RB_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3673_19 : ~halts (TM_from_str "1RB1LB_1RC1RD_1LD0RE_1RF0LA_1LC0RE_1RB1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LD_1RD0LE_1LF0RA_1RC0LE_1LB1LG_---0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3673_20 : ~halts (TM_from_str "1RB1LB_1RC1RG_0LD0RA_1RE1LD_---0LF_1LG1LF_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LG_0RD0LA_1LE1RD_---0RF_1RG1RF_1RB0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3673_21 : ~halts (TM_from_str "1RB1LB_1RC1RG_1RD0LC_1LE0RE_1RF1LC_1RB0RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LG_1LD0RC_1RE0LE_1LF1RC_1LB0LD_---1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3673_22 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LC_1RE0LE_1RF1LE_0RB1RG_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RC_1LE0RE_1LF1RE_0LB1LG_1LE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3673_23 : ~halts (TM_from_str "1RB1LC_0LA0LF_1RD0RB_0RE0RC_1LF1LB_1LB0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RF_1LD0LB_0LE0LC_1RF1RB_1RB0RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3673_24 : ~halts (TM_from_str "1RB1LC_0LA0RF_1RD1LC_1RG1LE_---0LF_1RD0LD_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LF_1LD1RC_1LG1RE_---0RF_1LD0RD_1RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
