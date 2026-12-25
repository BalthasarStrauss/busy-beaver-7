(* CTL7D_624.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 624) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_624_00 : ~halts (TM_from_str "1RB0RD_1RC0LE_1LA0RA_1RC1LC_1LG0LF_1RA1LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RE_1RA0LA_1LC1RC_1RG0RF_1LA1RB_---0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_624_01 : ~halts (TM_from_str "1RB0RD_1RC0LE_1LD---_1RG1LE_0RG0LF_0LE1LG_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RE_1RD---_1LG1RE_0LG0RF_0RE1RG_1LA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_624_02 : ~halts (TM_from_str "1RB0RD_1RC0LE_1LD0RB_1RE1LC_0LD0RF_0RG1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RE_1RD0LB_1LE1RC_0RD0LF_0LG1LF_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_624_03 : ~halts (TM_from_str "1RB0RD_1RC0LE_1LD1LF_0RG1LE_0LC1LB_---1LC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RE_1RD1RF_0LG1RE_0RC1RB_---1RC_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_624_04 : ~halts (TM_from_str "1RB0RD_1RC0LE_1LD1RA_0LE1LD_1RF1LG_0RB---_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RE_1RD1LA_0RE1RD_1LF1RG_0LB---_0RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_624_05 : ~halts (TM_from_str "1RB0RD_1RC0LE_1LD1RF_1RA0RE_1LF1LE_1RG1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RE_1RD1LF_1LA0LE_1RF1RE_1LG1RD_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_624_06 : ~halts (TM_from_str "1RB0RD_1RC0LE_1RD0RA_1LB1LC_1LB1LF_0LB0LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RE_1LD0LA_1RB1RC_1RB1RF_0RB0RG_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_624_07 : ~halts (TM_from_str "1RB0RD_1RC0LE_1RD0RA_1LB1LC_1LB1LF_0LB1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RE_1LD0LA_1RB1RC_1RB1RF_0RB1RG_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_624_08 : ~halts (TM_from_str "1RB0RD_1RC0LE_1RD1RF_1RE0RB_1LB1LD_1RG---_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RE_1LD1LF_1LE0LB_1RB1RD_1LG---_0RA0LA") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_624_09 : ~halts (TM_from_str "1RB0RD_1RC0LE_1RD1RG_1LB0LF_1RE0LD_1LB1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RE_1LD1LG_1RB0RF_1LE0RD_1RB1RA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_624_10 : ~halts (TM_from_str "1RB0RD_1RC0LF_0LD0RC_0RG1RE_1LB---_1RB0LB_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_0RD0LC_0LG1LE_1RB---_1LB0RB_1LA1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_624_11 : ~halts (TM_from_str "1RB0RD_1RC0LF_0LD0RG_0RF0RE_1LC---_1LB0LB_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_0RD0LG_0LF0LE_1RC---_1RB0RB_1LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_624_12 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0LA_1RA0LE_1LC0RF_0LE1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD0RA_1LA0RE_1RC0LF_0RE1RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_624_13 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0LA_1RA0LE_1RF1LC_0LE1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD0RA_1LA0RE_1LF1RC_0RE1RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_624_14 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0LA_1RA1LE_0RB0RB_1LC1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD0RA_1LA1RE_0LB0LB_1RC1RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_624_15 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0RE_1LB1LD_0RG1RF_1RA1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD0LE_1RB1RD_0LG1LF_1LA1RA_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_624_16 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0RF_---1LE_1LA1RE_1RA0LG_1RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD0LF_---1RE_1RA1LE_1LA0RG_1LG1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_624_17 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0RG_0LC0LE_0LG0LF_0LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD0LG_0RC0RE_0RG0RF_0RB1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_624_18 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0RG_0LC0LE_1RB0LF_0LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD0LG_0RC0RE_1LB0RF_0RB1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_624_19 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD1LC_1RG0LE_---1LF_0LD1RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD1RC_1LG0RE_---1RF_0RD1LG_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_624_20 : ~halts (TM_from_str "1RB0RD_1RC0LF_1RD0LB_1RE0RC_1LF0LA_---0LG_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_1LD0RB_1LE0LC_1RF0RA_---0RG_1RC1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_624_21 : ~halts (TM_from_str "1RB0RD_1RC0LG_0LD0RA_0RA1LE_0LA0LF_0LB0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RG_0RD0LA_0LA1RE_0RA0RF_0RB0RF_---0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_624_22 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LA0RA_---1LE_0LF0LB_0RG0LE_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RG_1RA0LA_---1RE_0RF0RB_0LG0RE_0LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_624_23 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LA0RB_---1RE_0RF0RA_1LG1LC_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RG_1RA0LB_---1LE_0LF0LA_1RG1RC_1RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_624_24 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LD0LA_1RA1LE_0RB1RF_---1LA_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RG_1RD0RA_1LA1RE_0LB1LF_---1RA_1RC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
