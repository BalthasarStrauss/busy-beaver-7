(* CTL7D_1350.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1350) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1350_00 : ~halts (TM_from_str "1RB1RA_1LC0LG_0LD0LC_0RE0LB_1RF1RA_0RA0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_0RD0RC_0LE0RB_1LF1LA_0LA0LD_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1350_01 : ~halts (TM_from_str "1RB1RA_1LC0LG_0LD1LB_0RE---_1RF0LG_0RE0RA_0LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_0RD1RB_0LE---_1LF0RG_0LE0LA_0RE1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1350_02 : ~halts (TM_from_str "1RB1RA_1LC0LG_0LE0LD_0LB1LB_1LF1LC_1RA---_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_0RE0RD_0RB1RB_1RF1RC_1LA---_0RD0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1350_03 : ~halts (TM_from_str "1RB1RA_1LC0LG_0RD0LB_0RE1RC_1RF0RA_0LA---_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_0LD0RB_0LE1LC_1LF0LA_0RA---_0RA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1350_04 : ~halts (TM_from_str "1RB1RA_1LC0LG_0RD0LB_0RE1RC_1RF0RA_1RB---_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_0LD0RB_0LE1LC_1LF0LA_1LB---_0RA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1350_05 : ~halts (TM_from_str "1RB1RA_1LC0LG_0RD0LB_0RF1RE_0RD---_1RG0RA_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_0LD0RB_0LF1LE_0LD---_1LG0LA_0RA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1350_06 : ~halts (TM_from_str "1RB1RA_1LC0LG_1LE1LD_1LB0RF_1LF---_1RA0RG_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_1RE1RD_1RB0LF_1RF---_1LA0LG_0RD1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1350_07 : ~halts (TM_from_str "1RB1RA_1LC0LG_1RA1LD_1LB1RE_1RF0RD_1LD---_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_1LA1RD_1RB1LE_1LF0LD_1RD---_0RB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1350_08 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_0LE0LG_0RF1LD_0RG0LC_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_0RE0RG_0LF1RD_0LG0RC_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1350_09 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_0LE1LE_0RF1LD_0RG0LA_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_0RE1RE_0LF1RD_0LG0RA_0LA0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1350_10 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_0LE1LE_1LF0LG_1LA1RC_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_0RE1RE_1RF0RG_1RA1LC_0RA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1350_11 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_0LE1LG_1RF1LD_0RA0LC_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_0RE1RG_1LF1RD_0LA0RC_0RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1350_12 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE0LA_1LF0RC_1LA0LG_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_1RE0RA_1RF0LC_1RA0RG_1LD1RC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1350_13 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE0LA_1LF0RF_1LA0LG_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_1RE0RA_1RF0LF_1RA0RG_1RE1RC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1350_14 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE0LF_0RB0RF_1RB0LG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_1RE0RF_0LB0LF_1LB0RG_1RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1350_15 : ~halts (TM_from_str "1RB1RA_1LC0RA_---1LD_1LE1LG_1LF0LD_1RB0RC_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_---1RD_1RE1RG_1RF0RD_1LB0LC_0RB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1350_16 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LA0LD_1RE0LF_0RC0LA_1LG1LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RA0RD_1LE0RF_0LC0RA_1RG1RB_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1350_17 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LD0LC_0LE0RA_1RE0RF_1RG0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RD0RC_0RE0LA_1LE0LF_1LG0RA_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1350_18 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LD0LC_1RE0LG_0RD1RF_1LA---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RD0RC_1LE0RG_0LD1LF_1RA---_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1350_19 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LE0LD_0LC1LB_1RF0RG_1RE---_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RE0RD_0RC1RB_1LF0LG_1LE---_1RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1350_20 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF0LD_0LE1LB_1RA1LG_0RD---_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF0RD_0RE1RB_1LA1RG_0LD---_1RE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1350_21 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF0LD_0LE1LB_1RA1LG_1RA---_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF0RD_0RE1RB_1LA1RG_1LA---_1RE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1350_22 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RA0LD_0LE0LF_0RC1LD_1RB0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LA0RD_0RE0RF_0LC1RD_1LB0RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1350_23 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB0LD_0LE0LF_0RB1LD_1RB0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB0RD_0RE0RF_0LB1RD_1LB0RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1350_24 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB0LD_1LE1LF_1RF0LG_0LC1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB0RD_1RE1RF_1LF0RG_0RC1RD_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
