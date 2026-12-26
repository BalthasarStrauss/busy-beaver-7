(* CTL7D_1909.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1909) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1909_00 : ~halts (TM_from_str "1RB1RF_1RC0LC_1LD1RA_1RF1LE_0RB0LD_1RG0RD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RC_1RD1LA_1LF1RE_0LB0RD_1LG0LD_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1909_01 : ~halts (TM_from_str "1RB1RF_1RC0LC_1LD1RD_1LE1LD_1RA1LF_1RG0LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RC_1RD1LD_1RE1RD_1LA1RF_1LG0RB_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1909_02 : ~halts (TM_from_str "1RB1RF_1RC0LC_1RD0LE_1LB---_1LE0LF_1RG1LF_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RC_1LD0RE_1RB---_1RE0RF_1LG1RF_0LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1909_03 : ~halts (TM_from_str "1RB1RF_1RC0LC_1RD0RC_1LE1RA_1RF0LE_0RG---_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RC_1LD0LC_1RE1LA_1LF0RE_0LG---_0RD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1909_04 : ~halts (TM_from_str "1RB1RF_1RC0LD_0LD0RA_0LE1LE_0LG1LB_1RA1LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_0RD0LA_0RE1RE_0RG1RB_1LA1RE_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1909_05 : ~halts (TM_from_str "1RB1RF_1RC0LD_0LD0RA_0LE1LE_0LG1LB_1RA1RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_0RD0LA_0RE1RE_0RG1RB_1LA1LC_---0RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1909_06 : ~halts (TM_from_str "1RB1RF_1RC0LD_0RD---_0LE0LE_1LE0LF_1RG1LF_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_0LD---_0RE0RE_1RE0RF_1LG1RF_0LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1909_07 : ~halts (TM_from_str "1RB1RF_1RC0LD_0RD---_1LC0LE_1LE0LF_1RG1LF_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_0LD---_1RC0RE_1RE0RF_1LG1RF_0LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1909_08 : ~halts (TM_from_str "1RB1RF_1RC0LD_0RD0RE_0LE0LG_1LF---_1RA1LB_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_0LD0LE_0RE0RG_1RF---_1LA1RB_0RF1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1909_09 : ~halts (TM_from_str "1RB1RF_1RC0LD_0RD0RE_1LE0LE_1RA0LA_1LD1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_0LD0LE_1RE0RE_1LA0RA_1RD1LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1909_10 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB0RG_1LE0LD_1RA0LE_0RB0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RB0LG_1RE0RD_1LA0RE_0LB0LD_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1909_11 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB0RG_1RE0LB_0RA0LG_0LE---_1RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RB0LG_1LE0RB_0LA0RG_0RE---_1LG1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1909_12 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB1RG_1LE1LD_0RF1LA_0RA1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RB1LG_1RE1RD_0LF1RA_0LA1RC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1909_13 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB1RG_1LE1LD_0RF1LA_1LA1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RB1LG_1RE1RD_0LF1RA_1RA1RC_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1909_14 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD0LG_0LE0RE_1LF1RE_0RA0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RD0RG_0RE0LE_1RF1LE_0LA0RC_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1909_15 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD0RA_0RC1LE_1LB0LE_1RD0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RD0LA_0LC1RE_1RB0RE_1LD0LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1909_16 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD0RE_1RF1LC_---1LA_0RG0RA_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RD0LE_1LF1RC_---1RA_0LG0LA_0LB1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1909_17 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD0RG_1LE0LD_1RA0LE_0RB0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RD0LG_1RE0RD_1LA0RE_0LB0LD_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1909_18 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD1LC_1RA1LE_1RC0LE_1RG0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RD1RC_1LA1RE_1LC0RE_1LG0LA_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1909_19 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD1LC_1RA1LE_1RC0LE_1RG0RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RD1RC_1LA1RE_1LC0RE_1LG0LA_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1909_20 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD1RB_0LB1LE_1RA0RB_0RG0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RD1LB_0RB1RE_1LA0LB_0LG0RE_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1909_21 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD1RE_0RG0LC_0RA0RC_1LB---_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RD1LE_0LG0RC_0LA0LC_1RB---_1RF0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1909_22 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD1RE_1LB0LC_0RC0RA_1LG0LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RD1LE_1RB0RC_0LC0LA_1RG0RE_---0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1909_23 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD1RE_1LB0LC_0RC0RA_1RD1RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RD1LE_1RB0RC_0LC0LA_1LD1LG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1909_24 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LD1RE_1RF1LC_---0LD_0RG0RA_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RD1LE_1LF1RC_---0RD_0LG0LA_0LB0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
