(* CTL7D_1709.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1709) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1709_00 : ~halts (TM_from_str "1RB0RF_1LC0LF_0LD1LB_1RE0LG_1LF0RA_0RB1RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_0RD1RB_1LE0RG_1RF0LA_0LB1LE_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1709_01 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_0RB1LE_1RC0LG_0RE1LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_0LB1RE_1LC0RG_0LE1RF_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1709_02 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE0LD_0RB0LB_0LF1LG_1RD0LB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE0RD_0LB0RB_0RF1RG_1LD0RB_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1709_03 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LE0RD_1LF1LB_0RA0LC_0LG0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RE0LD_1RF1RB_0LA0RC_0RG0RC_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1709_04 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RA0LD_0LC1RE_0RF1RG_1LD0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LA0RD_0RC1LE_0LF1LG_1RD0LD_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1709_05 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RE0LD_0LC1LB_1LA1LC_0LG1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LE0RD_0RC1RB_1RA1RC_0RG1LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1709_06 : ~halts (TM_from_str "1RB0RF_1LC0RC_1LE0LD_1RA0RB_1LD0LC_---0RG_1LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1RE0RD_1LA0LB_1RD0RC_---0LG_1RG1LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1709_07 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RG0LD_0RE1LD_1LF0LA_1RA0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LC_1LG0RD_0LE1RD_1RF0RA_1LA0RF_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1709_08 : ~halts (TM_from_str "1RB0RF_1LC0RD_1LE1LA_1LC0RE_1RA0RG_1RF0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1RE1RA_1RC0LE_1LA0LG_1LF0RD_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1709_09 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LA1LD_1LB---_0RD0RA_0RG0LD_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RA1RD_1RB---_0LD0LA_0LG0RD_1LD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1709_10 : ~halts (TM_from_str "1RB0RF_1LC0RF_---0LD_1LE1LB_1LA0LA_1RA0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_---0RD_1RE1RB_1RA0RA_1LA0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1709_11 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LE0RD_1LG1LB_1RA1RF_1LD1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_0RE0LD_1RG1RB_1LA1LF_1RD1LA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1709_12 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LE0LD_0LC1LF_1RE0RA_1LE0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_0RE0RD_0RC1RF_1LE0LA_1RE0RD_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1709_13 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA1LD_0LE1LA_1RC1LD_0RE1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1LA1RD_0RE1RA_1LC1RD_0LE1LE_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1709_14 : ~halts (TM_from_str "1RB0RF_1LC1LB_1LD1LA_0RE0LC_0RG0RA_1RD1RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_1RD1RA_0LE0RC_0LG0LA_1LD1LA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1709_15 : ~halts (TM_from_str "1RB0RF_1LC1LE_0LD0LB_1RA0RA_0LG0LA_1RA0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_0RD0RB_1LA0LA_0RG0RA_1LA0RB_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1709_16 : ~halts (TM_from_str "1RB0RF_1LC1LG_1RG1LD_1RE---_0RB0LF_0LC0LE_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_1LG1RD_1LE---_0LB0RF_0RC0RE_1RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1709_17 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LE0RD_0RG1LE_1LA1LD_0RE1RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RE0LD_0LG1RE_1RA1RD_0LE1LD_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1709_18 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LA0LD_1LE0LG_1LF0LC_1LC0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RA0RD_1RE0RG_1RF0RC_1RC0LA_---0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1709_19 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0RG---_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0LG---_1RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1709_20 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0RG---_1LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0LG---_1RG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1709_21 : ~halts (TM_from_str "1RB0RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_1LD1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_1RD1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1709_22 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RA0LD_0LE0LG_1LF0RG_1RA---_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LC_1LA0RD_0RE0RG_1RF0LG_1LA---_0RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1709_23 : ~halts (TM_from_str "1RB0RF_1LC1RE_---0LD_1RA1LG_1LA0LB_1LG1RD_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_---0RD_1LA1RG_1RA0RB_1RG1LD_0RA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1709_24 : ~halts (TM_from_str "1RB0RF_1LC1RE_0LA0LD_1RE0LE_0RB0LF_1RG1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0RA0RD_1LE0RE_0LB0RF_1LG1LB_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
