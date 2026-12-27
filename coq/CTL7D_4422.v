(* CTL7D_4422.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4422) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4422_00 : ~halts (TM_from_str "1RB---_0RC0RB_0RD1RG_1LD0LE_1LF1LD_0LA1LE_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD1LG_1RD0RE_1RF1RD_0RA1RE_0LB1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4422_01 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0RG_1LD0LE_1LF1LA_0LA1LE_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0LG_1RD0RE_1RF1RA_0RA1RE_1LF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4422_02 : ~halts (TM_from_str "1RB---_0RC0RB_1LD1RG_1LD0LE_1LF0LB_0LA1LE_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD1LG_1RD0RE_1RF0RB_0RA1RE_0LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4422_03 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0RG_0RB0LE_0LE1LF_1LA0LF_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0LG_0LB0RE_0RE1RF_1RA0RF_1RB1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4422_04 : ~halts (TM_from_str "1RB---_1LC0LF_1RF1RD_1LF0RE_0RC0LF_1LB0RG_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1LF1LD_1RF0LE_0LC0RF_1RB0LG_0RA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4422_05 : ~halts (TM_from_str "1RB---_1LC0LG_1LD0RD_1LE0LD_0RE1RF_0RB1RA_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1RD0LD_1RE0RD_0LE1LF_0LB1LA_1LE1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4422_06 : ~halts (TM_from_str "1RB---_1LC0RD_1LF1LA_0RD0RE_1LC0LG_1RE0LF_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RF1RA_0LD0LE_1RC0RG_1LE0RF_1RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4422_07 : ~halts (TM_from_str "1RB---_1LC0RD_1RB1LA_0RD0RE_1LF0LB_0LF1LG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1LB1RA_0LD0LE_1RF0RB_0RF1RG_1RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4422_08 : ~halts (TM_from_str "1RB---_1LC1RE_0LC1LD_1LA0LD_1LG0RF_1LG1RE_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RC1RD_1RA0RD_1RG0LF_1RG1LE_0LE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4422_09 : ~halts (TM_from_str "1RB---_1LC1RE_0RB1LD_1LA0LD_1LG1RF_0RF0RE_0LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0LB1RD_1RA0RD_1RG1LF_0LF0LE_0RG0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4422_10 : ~halts (TM_from_str "1RB---_1LC1RF_0RF0RD_1LG0RE_1LA0LE_0LC0RB_0LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LF0LD_1RG0LE_1RA0RE_0RC0LB_0RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4422_11 : ~halts (TM_from_str "1RB---_1RC0LB_1RD0LF_1RE0RA_1LC1RG_1RD1LB_0RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1LD0RF_1LE0LA_1RC1LG_1LD1RB_0LG0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4422_12 : ~halts (TM_from_str "1RB---_1RC0LF_0RD0LE_1LE0RG_0LE1LB_0LA0LF_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_0LD0RE_1RE0LG_0RE1RB_0RA0RF_0LG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4422_13 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0RG_1LA0LE_1LF0RC_1RF1LE_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD0LG_1RA0RE_1RF0LC_1LF1RE_0RB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4422_14 : ~halts (TM_from_str "1RB---_1RC0RC_1LD1RC_0RG0LE_0LF1LE_0LD0RB_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD1LC_0LG0RE_0RF1RE_0RD0LB_0LA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4422_15 : ~halts (TM_from_str "1RB---_1RC0RE_0RD1LE_1LE0LG_1LF0LE_0LG0LE_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_0LD1RE_1RE0RG_1RF0RE_0RG0RE_0LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4422_16 : ~halts (TM_from_str "1RB0LA_1LC0LC_1LG0LD_1RE---_0RE0RF_1LC1LA_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RC_1RG0RD_1LE---_0LE0LF_1RC1RA_0LB1LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4422_17 : ~halts (TM_from_str "1RB0LA_1LC1RE_0LD1LD_1RB0RF_1LE0RB_0LF1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_0RD1RD_1LB0LF_1RE0LB_0RF1LG_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4422_18 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LD0RD_0RG0LE_1LA1LF_1LB---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_1RD0LD_0LG0RE_1RA1RF_1RB---_0LG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4422_19 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LD0RD_0RG0LE_1LA1LF_1LC---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_1RD0LD_0LG0RE_1RA1RF_1RC---_0LG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4422_20 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LD1RG_0LE1LD_1RA0LC_0RA0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LF_1RD1LG_0RE1RD_1LA0RC_0LA0LE_1RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4422_21 : ~halts (TM_from_str "1RB0LC_0LA0LF_1LD1LC_1RE0LG_0LB0RF_0RE1RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0RF_1RD1RC_1LE0RG_0RB0LF_0LE1LC_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4422_22 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA0LG_1RE1RB_1LF0RE_1LE1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1RA0RG_1LE1LB_1RF0LE_1RE1LD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4422_23 : ~halts (TM_from_str "1RB0LC_1LC1LF_1RG1LD_0LE1LC_0RF1LB_1LA0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RF_1LG1RD_0RE1RC_0LF1RB_1RA0LA_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4422_24 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LD---_1LG0RE_0LA0RF_1LD1LA_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_1RD---_1RG0LE_0RA0LF_1RD1RA_0RE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
