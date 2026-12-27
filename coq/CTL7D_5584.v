(* CTL7D_5584.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5584) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5584_00 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1LC_0LG1LE_0LE1RA_1LF0RG_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD1RC_0RG1RE_0RE1LA_1RF0LG_0LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5584_01 : ~halts (TM_from_str "1RB0RF_1RC0LA_1LD0LE_0RF0LC_0LD0RA_1RG0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RA_1RD0RE_0LF0RC_0RD0LA_1LG0LB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5584_02 : ~halts (TM_from_str "1RB0RF_1RC0RB_1LD1RE_0LG0LE_1RB1LA_0RA0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LB_1RD1LE_0RG0RE_1LB1RA_0LA0RC_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5584_03 : ~halts (TM_from_str "1RB0RG_0LC0LE_1RD0LB_1RE1LF_1LC1RG_---0RA_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RE_1LD0RB_1LE1RF_1RC1LG_---0LA_0LD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5584_04 : ~halts (TM_from_str "1RB0RG_0LC0RD_---1LA_0RE1RD_1LF0LA_1LE1RG_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LD_---1RA_0LE1LD_1RF0RA_1RE1LG_0RD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5584_05 : ~halts (TM_from_str "1RB0RG_0RC0LF_0RD0LC_1LE---_0LE1RA_1LF1LA_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_0LD0RC_1RE---_0RE1LA_1RF1RA_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5584_06 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD---_0LD1RA_1LE0RF_1LA0RG_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_1RD---_0RD1LA_1RE0LF_1RA0LG_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5584_07 : ~halts (TM_from_str "1RB0RG_1LC---_0LC1RD_1RE1RD_0RB0RF_1LF0RA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0RC1LD_1LE1LD_0LB0LF_1RF0LA_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5584_08 : ~halts (TM_from_str "1RB0RG_1LC---_0LG1LD_1RE0LC_1LF0RE_0LD0RA_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0RG1RD_1LE0RC_1RF0LE_0RD0LA_1RB0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5584_09 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LA1LD_0RE1LC_1RF0LD_1LG1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RA1RD_0LE1RC_1LF0RD_1RG1LE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5584_10 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RB0LD_0LE0LB_0RF1LD_0RB---_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1LB0RD_0RE0RB_0LF1RD_0LB---_1RC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5584_11 : ~halts (TM_from_str "1RB0RG_1LC0RB_0LD0LC_1LE1RA_1LF0RE_1RB1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LB_0RD0RC_1RE1LA_1RF0LE_1LB1RG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5584_12 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LF0LD_0RD1LE_0LC0LC_1LG---_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RF0RD_0LD1RE_0RC0RC_1RG---_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5584_13 : ~halts (TM_from_str "1RB0RG_1LC1RD_1RB1LC_---1RE_1RA0LF_0RD1LF_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_1LB1RC_---1LE_1LA0RF_0LD1RF_0LC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5584_14 : ~halts (TM_from_str "1RB0RG_1LC1RD_1RB1LC_---1RE_1RA0LF_0RD1LF_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_1LB1RC_---1LE_1LA0RF_0LD1RF_0LC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5584_15 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0LC_1LF0LE_0RF0RC_1RA0RC_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD0RC_1RF0RE_0LF0LC_1LA0LC_1LE0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5584_16 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1LB_1LF1LE_1LC0LE_0RC---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD1RB_1RF1RE_1RC0RE_0LC---_0LE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5584_17 : ~halts (TM_from_str "1RB1LA_0LC0RD_1LA0RD_1LE0RA_1LF---_1LG0LE_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LD_1RA0LD_1RE0LA_1RF---_1RG0RE_0LB0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5584_18 : ~halts (TM_from_str "1RB1LA_1LC0LD_1RA0LB_0LG0RE_1RF0LA_1RB1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RD_1LA0RB_0RG0LE_1LF0RA_1LB1LE_---1LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5584_19 : ~halts (TM_from_str "1RB1LA_1RC1LB_1RD1RE_1LE---_1RG0LF_0RE1LF_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RB_1LD1LE_1RE---_1LG0RF_0LE1RF_0RA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5584_20 : ~halts (TM_from_str "1RB1LB_0LC---_0LG1LD_1RE0RD_1LA0LF_0RD1RF_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC---_0RG1RD_1LE0LD_1RA0RF_0LD1LF_0RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5584_21 : ~halts (TM_from_str "1RB1LB_0RC0LE_1LD0RA_1LE1LA_1RF0LF_1LC1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RE_1RD0LA_1RE1RA_1LF0RF_1RC1LG_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5584_22 : ~halts (TM_from_str "1RB1LB_0RC0RE_1LD1RC_0RB1LE_1LF0LD_0LG1LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0LE_1RD1LC_0LB1RE_1RF0RD_0RG1RC_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5584_23 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD0RC_1RE0LA_1LE1RC_0LG0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RF_1RD0LC_1LE0RA_1RE1LC_0RG0RD_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5584_24 : ~halts (TM_from_str "1RB1LB_1LC0RF_0LD0RA_0RE0LB_1RA0RG_1RE0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LF_0RD0LA_0LE0RB_1LA0LG_1LE0RC_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
