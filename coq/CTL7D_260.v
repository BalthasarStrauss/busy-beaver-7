(* CTL7D_260.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 260) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_260_00 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD---_0RE0LG_1LF1RD_1RG0RF_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_0RD---_0LE0RG_1RF1LD_1LG0LF_1RD1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_260_01 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD1LC_1LE0LG_1RB---_0RD1RA_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_0RD1RC_1RE0RG_1LB---_0LD1LA_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_260_02 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD1RB_1RE1LG_0RB0RA_---0RG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_0RD1LB_1LE1RG_0LB0LA_---0LG_1LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_260_03 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD---_1LE0RG_0LF0RF_0RA0LE_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD---_1RE0LG_0RF0LF_0LA0RE_1RB0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_260_04 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD---_1LE1LD_0RF1LG_0RG0LB_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD---_1RE1RD_0LF1RG_0LG0RB_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_260_05 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD---_1LE1LD_1LA1LG_0RG0LG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD---_1RE1RD_1RA1RG_0LG0RG_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_260_06 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD---_1LE1LD_1LA1LG_0RG0RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD---_1RE1RD_1RA1RG_0LG0LG_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_260_07 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD---_1LE1LD_1LA1LG_1LG0RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD---_1RE1RD_1RA1RG_1RG0LG_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_260_08 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD0LA_1RE1RB_0RA0RD_1RD0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD0RA_1LE1LB_0LA0LD_1LD0LG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_260_09 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD0LF_1LE1LA_1RB1LG_1RA0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD0RF_1RE1RA_1LB1RG_1LA0LA_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_260_10 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD0LG_1LE1RC_0LF0RF_0RA0LE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD0RG_1RE1LC_0RF0LF_0LA0RE_---1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_260_11 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD0RF_1LE1LA_1RC0RA_1LG1RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD0LF_1RE1RA_1LC0LA_1RG1LE_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_260_12 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LA_0LD1RE_1RB---_0RG0RC_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD0RA_0RD1LE_1LB---_0LG0LC_1LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_260_13 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LA_0RE---_1RE1RA_1RF0RG_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD0RA_0LE---_1LE1LA_1LF0LG_0RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_260_14 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LA_0RE0RG_1RE1RA_0LD---_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD0RA_0LE0LG_1LE1LA_0RD---_1RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_260_15 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LA_0RE0RG_1RE1RA_0RG---_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD0RA_0LE0LG_1LE1LA_0LG---_1RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_260_16 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LA_0RE1LC_1RE1RA_1RG---_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD0RA_0LE1RC_1LE1LA_1LG---_0RB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_260_17 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LA_0RE1LC_1RE1RA_1RG---_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD0RA_0LE1RC_1LE1LA_1LG---_1LG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_260_18 : ~halts (TM_from_str "1RB0LC_1LA1RG_0LD1LC_1LE0LE_1RD0RF_1RA0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_0RD1RC_1RE0RE_1LD0LF_1LA0RD_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_260_19 : ~halts (TM_from_str "1RB0LC_1LA1RG_0RC1LD_0LE1RA_1LF0LF_0RD0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_0LC1RD_0RE1LA_1RF0RF_0LD0LE_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_260_20 : ~halts (TM_from_str "1RB0LC_1LA1RG_0RD1LD_0LE1RA_1LF0LF_0RD0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_0LD1RD_0RE1LA_1RF0RF_0LD0LE_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_260_21 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD0LA_0RE1RF_1LE1RD_0LB1RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_1RD0RA_0LE1LF_1RE1LD_0RB1LA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_260_22 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD0RF_1LE1LA_1RC0RA_1LC1RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_1RD0LF_1RE1RA_1LC0LA_1RC1LE_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_260_23 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD0LA_0RE0RD_1RF1RC_0LC0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_1LD0RA_0LE0LD_1LF1LC_0RC0RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_260_24 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD0LA_0RE0RD_1RF1RC_0LC1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_1LD0RA_0LE0LD_1LF1LC_0RC1LA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
