(* CTL7D_1490.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1490) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1490_00 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LD0RA_0RG1LE_1LB1LF_1RA1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RD0LA_0LG1RE_1RB1RF_1LA1RG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1490_01 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LD0RA_0RG1LE_1LB1LF_1RA1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RD0LA_0LG1RE_1RB1RF_1LA1RG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1490_02 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LD0RE_0LF0LA_1LB1RE_1LA0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RD0LE_0RF0RA_1RB1LE_1RA0RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1490_03 : ~halts (TM_from_str "1RB1RC_1RC0LD_1RD1RE_1LB1LE_0RB0LF_1LA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1LD1LE_1RB1RE_0LB0RF_1RA0LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1490_04 : ~halts (TM_from_str "1RB1RC_1RC0LE_0RD1RA_1RE1RG_1LF1LE_0RD0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RE_0LD1LA_1LE1LG_1RF1RE_0LD0RF_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1490_05 : ~halts (TM_from_str "1RB1RC_1RC0LE_1RD0RB_0RE0RA_1LF0RG_1LC0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RE_1LD0LB_0LE0LA_1RF0LG_1RC0RD_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1490_06 : ~halts (TM_from_str "1RB1RC_1RC0LE_1RD0RB_0RE0RA_1LF1RG_1LC0LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RE_1LD0LB_0LE0LA_1RF1LG_1RC0RD_1RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1490_07 : ~halts (TM_from_str "1RB1RC_1RC0LE_1RD0RB_0RE0RA_1LF1RG_1LC0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RE_1LD0LB_0LE0LA_1RF1LG_1RC0RD_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1490_08 : ~halts (TM_from_str "1RB1RC_1RC0LE_1RD0RB_1LE0RF_1LB0LB_1RA0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RE_1LD0LB_1RE0LF_1RB0RB_1LA0LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1490_09 : ~halts (TM_from_str "1RB1RC_1RC0LE_1RD0RB_1LE1RF_1LB0LB_0LF0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RE_1LD0LB_1RE1LF_1RB0RB_0RF0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1490_10 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD0LG_0RB0LE_1RF0LD_1RA0RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RF_1RD0RG_0LB0RE_1LF0RD_1LA0LC_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1490_11 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD0RD_1RF0LE_0LC0LE_1RA0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RF_1RD0LD_1LF0RE_0RC0RE_1LA0LG_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1490_12 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD0RF_1RA0LE_0RC0LD_1RA0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RF_1RD0LF_1LA0RE_0LC0RD_1LA0LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1490_13 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD0RF_1RA0LE_1RB0LD_1RA0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RF_1RD0LF_1LA0RE_1LB0RD_1LA0LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1490_14 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD0RF_1RA0LE_1RB0LD_1RA1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RF_1RD0LF_1LA0RE_1LB0RD_1LA1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1490_15 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD0RG_1RF1LE_1RA0LC_---1RA_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RF_1RD0LG_1LF1RE_1LA0RC_---1LA_1RC1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1490_16 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD1RA_0LA0LE_0LC0LB_1LG0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RF_1RD1LA_0RA0RE_0RC0RB_1RG0LA_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1490_17 : ~halts (TM_from_str "1RB1RC_1RC0LF_1RD0LB_1RE0RG_1LE1LC_0LC1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RF_1LD0RB_1LE0LG_1RE1RC_0RC1LE_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1490_18 : ~halts (TM_from_str "1RB1RC_1RC0LF_1RD1LC_1LE0RA_0LB1LE_1RD0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RF_1LD1RC_1RE0LA_0RB1RE_1LD0RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1490_19 : ~halts (TM_from_str "1RB1RC_1RC0LF_1RD1LC_1LE0RA_1RF1LE_1RD1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RF_1LD1RC_1RE0LA_1LF1RE_1LD1RG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1490_20 : ~halts (TM_from_str "1RB1RC_1RC0LG_0RD1LF_1RE---_0RF0RA_1LB1RF_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RG_0LD1RF_1LE---_0LF0LA_1RB1LF_1RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1490_21 : ~halts (TM_from_str "1RB1RC_1RC0LG_0RD1RG_1LD1LE_0RA0LF_1LE0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RG_0LD1LG_1RD1RE_0LA0RF_1RE0RE_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1490_22 : ~halts (TM_from_str "1RB1RC_1RC0LG_1LD0RF_1RF0LE_1LB0LD_1LD0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RG_1RD0LF_1LF0RE_1RB0RD_1RD0LA_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1490_23 : ~halts (TM_from_str "1RB1RC_1RC0LG_1LD0RG_1RF0LE_1RB0LD_0LG---_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RG_1RD0LG_1LF0RE_1LB0RD_0RG---_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1490_24 : ~halts (TM_from_str "1RB1RC_1RC0RA_0LD1RF_1RA0LE_1LD1LB_1RG---_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LA_0RD1LF_1LA0RE_1RD1RB_1LG---_0LD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
