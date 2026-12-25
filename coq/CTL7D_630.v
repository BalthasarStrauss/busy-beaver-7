(* CTL7D_630.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 630) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_630_00 : ~halts (TM_from_str "1RB0RD_1RC1RE_1LD1RA_1RG1LB_1LF0LE_0RF0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LE_1RD1LA_1LG1RB_1RF0RE_0LF0RB_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_630_01 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LA1RA_1LE0RE_1LB0RF_0RG0LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RA1LA_1RE0LE_1RB0LF_0LG0RF_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_630_02 : ~halts (TM_from_str "1RB0RD_1RC1RF_0RD1LB_1RE1RA_0LC1LA_---0LG_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0LD1RB_1LE1LA_0RC1RA_---0RG_1RC1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_630_03 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LA0LB_1LE0LD_1LC0RA_1LE0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_1RA0RB_1RE0RD_1RC0LA_1RE0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_630_04 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LA1LE_1LC0LD_0RD1LD_---0RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_1RA1RE_1RC0RD_0LD1RD_---0LG_0LA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_630_05 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LD0LE_1RA0LC_1LC0RA_0RG---_0RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_1RD0RE_1LA0RC_1RC0LA_0LG---_0LE1LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_630_06 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LD1LE_0RB0RC_0LC0RG_1RA0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_1RD1RE_0LB0LC_0RC0LG_1LA0LE_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_630_07 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LD1RA_1LB0RE_1LB1LE_1RG0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_1RD1LA_1RB0LE_1RB1RE_1LG0RF_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_630_08 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LD1RA_1LE0LD_0LF0LG_0RA1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_1RD1LA_1RE0RD_0RF0RG_0LA1RF_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_630_09 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD0LC_0LE0RA_0LD1LC_1RG---_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_1LD0RC_0RE0LA_0RD1RC_1LG---_1RA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_630_10 : ~halts (TM_from_str "1RB0RD_1RC1RF_1RD1RG_1LA1LE_0LD0RF_0RC0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_1LD1LG_1RA1RE_0RD0LF_0LC0RE_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_630_11 : ~halts (TM_from_str "1RB0RD_1RC1RG_0LA---_1LE1RB_1LF0LF_1RB0LE_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_0RA---_1RE1LB_1RF0RF_1LB0RE_1RA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_630_12 : ~halts (TM_from_str "1RB0RD_1RC1RG_0LA---_1LE1RB_1LF0LF_1RB0LE_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_0RA---_1RE1LB_1RF0RF_1LB0RE_1RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_630_13 : ~halts (TM_from_str "1RB0RD_1RC1RG_0LD0RA_1RE1LD_1RA0LF_1RC0LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_0RD0LA_1LE1RD_1LA0RF_1LC0RE_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_630_14 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LA1LE_0RF1LB_0RD1LD_---0RG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_1RA1RE_0LF1RB_0LD1RD_---0LG_0LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_630_15 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD0LB_1RF0LE_1LC1LE_---0RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_1RD0RB_1LF0RE_1RC1RE_---0LG_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_630_16 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD0LE_1RA0LC_1RF1LC_1RE1RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_1RD0RE_1LA0RC_1LF1RC_1LE1LC_0LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_630_17 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD0RB_---1LE_0LF0LB_0RA0LE_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_1RD0LB_---1RE_0RF0RB_0LA0RE_0LF0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_630_18 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD0RD_1LE0LE_1RF0LD_1RA0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_1RD0LD_1RE0RE_1LF0RD_1LA0LE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_630_19 : ~halts (TM_from_str "1RB0RD_1RC1RG_1RD0RE_1LE1LD_0RF1LF_1RA0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_1LD0LE_1RE1RD_0LF1RF_1LA0RF_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_630_20 : ~halts (TM_from_str "1RB0RD_1RC1RG_1RD1RA_1LE1LD_0RF1LF_1RA0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_1LD1LA_1RE1RD_0LF1RF_1LA0RF_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_630_21 : ~halts (TM_from_str "1RB0RD_1RC1RG_1RD1RA_1LE1RA_0LF0LA_1RA0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_1LD1LA_1RE1LA_0RF0RA_1LA0RE_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_630_22 : ~halts (TM_from_str "1RB0RD_1RC1RG_1RD1RC_1LE1LD_0RF1LF_1RA0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_1LD1LC_1RE1RD_0LF1RF_1LA0RF_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_630_23 : ~halts (TM_from_str "1RB0RE_0LB0LC_1LD0LA_0LE1LD_1RF0LF_1RC0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB0RC_1RD0RA_0RE1RD_1LF0RF_1LC0RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_630_24 : ~halts (TM_from_str "1RB0RE_0LB0RC_1LD0LA_0LE1LD_1RF0LF_1RC0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB0LC_1RD0RA_0RE1RD_1LF0RF_1LC0RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
