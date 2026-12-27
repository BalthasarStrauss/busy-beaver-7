(* CTL7D_2529.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2529) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2529_00 : ~halts (TM_from_str "1RB0LF_1LC0RF_1RE0LD_0RB0LC_1RA1RB_1RE0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_1LE0RD_0LB0RC_1LA1LB_1LE0LG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2529_01 : ~halts (TM_from_str "1RB0LF_1LC0RF_1RE0LD_0RB0LC_1RA1RB_1RE0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_1LE0RD_0LB0RC_1LA1LB_1LE0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2529_02 : ~halts (TM_from_str "1RB0LF_1LC1LD_1RE1RB_0LB1LB_0RF1RA_1RG1RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RD_1LE1LB_0RB1RB_0LF1LA_1LG1LE_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2529_03 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LE0RD_---1RE_1RF0LE_1RG0RB_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1RE0LD_---1LE_1LF0RE_1LG0LB_0LB1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2529_04 : ~halts (TM_from_str "1RB0LF_1LC1RG_0LD1LD_0LE0LC_0RF1RB_1RE---_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_0RD1RD_0RE0RC_0LF1LB_1LE---_0LA1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2529_05 : ~halts (TM_from_str "1RB0LF_1LC1RG_0RD1RC_0LE1RA_1RF0LB_1RD0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_0LD1LC_0RE1LA_1LF0RB_1LD0RE_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2529_06 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RG_1LE0RF_0RD1LF_1RC0LA_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LG_1RE0LF_0LD1RF_1LC0RA_0RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2529_07 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RG_1LE0RF_1LE1LF_1RC0LA_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LG_1RE0LF_1RE1RF_1LC0RA_0LE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2529_08 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1RE_1LE0RF_0RC1LF_0LG0RA_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD1LE_1RE0LF_0LC1RF_0RG0LA_1LE1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2529_09 : ~halts (TM_from_str "1RB0LF_1RC0LD_1RD0RB_0LE0RG_---1LA_1LG1LB_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_1LD0LB_0RE0LG_---1RA_1RG1RB_0RA0RG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2529_10 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD0LE_0RE1RG_1LF0LD_1LA0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD0RE_0LE1LG_1RF0RD_1RA0RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2529_11 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD---_1RE0RD_1LA1RD_1LA0LG_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD---_1LE0LD_1RA1LD_1RA0RG_0RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2529_12 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0RG_0LE0RE_0LA1RF_1LA0RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0LG_0RE0LE_0RA1LF_1RA0LD_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2529_13 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RG_0RE0LE_1LF0RF_0LA1LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD0LG_0LE0RE_1RF0LF_0RA1RA_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2529_14 : ~halts (TM_from_str "1RB0LF_1RC0RC_0RD---_1RE0LF_1LF1RA_1LD0LG_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_0LD---_1LE0RF_1RF1LA_1RD0RG_1LC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2529_15 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0RA_0LF0LB_1LD1RF_1RG0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0LA_0RF0RB_1RD1LF_1LG0RA_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2529_16 : ~halts (TM_from_str "1RB0LF_1RC0RG_0RD---_1RE1RG_1LF0LB_1LA1LE_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_0LD---_1LE1LG_1RF0RB_1RA1RE_0RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2529_17 : ~halts (TM_from_str "1RB0LF_1RC1RD_0LD---_1LD0RE_1LF1RB_1LA1RG_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0RD---_1RD0LE_1RF1LB_1RA1LG_0RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2529_18 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RA_0RA0LE_---0LC_1LA1LF_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD0LA_0LA0RE_---0RC_1RA1RF_1RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2529_19 : ~halts (TM_from_str "1RB0LG_0LC0RD_---1LA_0RE0RC_1RF0LA_1LA1LF_0LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_---1RA_0LE0LC_1LF0RA_1RA1RF_0RF1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2529_20 : ~halts (TM_from_str "1RB0LG_0LC0RF_0RD1LD_1LE1RB_1LC0LE_1RG0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LF_0LD1RD_1RE1LB_1RC0RE_1LG0LA_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2529_21 : ~halts (TM_from_str "1RB0LG_0LC1LA_1RD1LC_---0RE_1RF1LC_1LG1RF_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RA_1LD1RC_---0LE_1LF1RC_1RG1LF_1RC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2529_22 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RD_0LE0LA_1RC0LF_0LD1RG_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LD_0RE0RA_1LC0RF_0RD1LG_0LF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2529_23 : ~halts (TM_from_str "1RB0LG_0RC---_1RD0RG_1RE1LA_1LF0LC_---1LC_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD0LG_1LE1RA_1RF0RC_---1RC_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2529_24 : ~halts (TM_from_str "1RB0LG_0RC---_1RD1LE_1RE1LA_1LF0LF_0LG0RC_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1LD1RE_1LE1RA_1RF0RF_0RG0LC_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
