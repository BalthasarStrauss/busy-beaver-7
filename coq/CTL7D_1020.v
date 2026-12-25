(* CTL7D_1020.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1020) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1020_00 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LB_1RF0LC_0RG0LD_1RE0RD_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RB_1LF0RC_0LG0RD_1LE0LD_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1020_01 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0LE_1RB0LC_0LC0RD_1RG0RF_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0RE_1LB0RC_0RC0LD_1LG0LF_1LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1020_02 : ~halts (TM_from_str "1RB---_1RC1RF_1LD1RD_1RE0LD_0RB1RB_0RG0LC_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD1LD_1LE0RD_0LB1LB_0LG0RC_0RG0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1020_03 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0LD_1RE0LC_0LD0RF_1RG0RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0RD_1LE0RC_0RD0LF_1LG0LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1020_04 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1LC_1RB1LE_0LC1LF_1LA0LD_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD1RC_1LB1RE_0RC1RF_1RA0RD_0LB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1020_05 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0LF_1RE0RC_1LF0RA_1LC0LC_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1LD0RF_1LE0LC_1RF0LA_1RC0RC_1LC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1020_06 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0LF_1RE0RC_1LF0RA_1LC0LC_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1LD0RF_1LE0LC_1RF0LA_1RC0RC_1LC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1020_07 : ~halts (TM_from_str "1RB0LA_0LC1RC_1RD1LA_0LD0RE_1RF---_0RG0RA_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LC_1LD1RA_0RD0LE_1LF---_0LG0LA_1RG1RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1020_08 : ~halts (TM_from_str "1RB0LA_0RC0LE_0LD1RE_1LA0RF_1RD1RG_1RD1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RE_0RD1LE_1RA0LF_1LD1LG_1LD1LA_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1020_09 : ~halts (TM_from_str "1RB0LA_0RC0LF_1RD1LD_1RE---_1LF0RG_0LB1LB_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RF_1LD1RD_1LE---_1RF0LG_0RB1RB_0RD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1020_10 : ~halts (TM_from_str "1RB0LA_0RC0RB_1LD0LF_1RE---_0LA1LC_1RA1LG_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LB_1RD0RF_1LE---_0RA1RC_1LA1RG_0RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1020_11 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD1RE_1LA0RF_1LB1RC_1RA1LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD1LE_1RA0LF_1RB1LC_1LA1RE_---1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1020_12 : ~halts (TM_from_str "1RB0LA_0RC1RB_1LD0RF_0LE0RG_0LC1LA_1LA0RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_1RD0LF_0RE0LG_0RC1RA_1RA0LD_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1020_13 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD1LE_1LA0RG_1LF0RG_---1LC_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD1RE_1RA0LG_1RF0LG_---1RC_0RC1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1020_14 : ~halts (TM_from_str "1RB0LA_0RC1RF_0RD1RA_1LE1RD_0LF1RG_1LD0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_0LD1LA_1RE1LD_0RF1LG_1RD0LE_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1020_15 : ~halts (TM_from_str "1RB0LA_0RC1RF_0RD1RA_1LE1RD_0LF1RG_1RD0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_0LD1LA_1RE1LD_0RF1LG_1LD0LE_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1020_16 : ~halts (TM_from_str "1RB0LA_0RC1RF_1LD1RF_1LE0LE_1RB0LD_1LG0RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_1RD1LF_1RE0RE_1LB0RD_1RG0LA_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1020_17 : ~halts (TM_from_str "1RB0LA_0RC1RF_1RD0LC_1LE0RF_0LF0LE_1LC1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_1LD0RC_1RE0LF_0RF0RE_1RC1LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1020_18 : ~halts (TM_from_str "1RB0LA_1LB1RC_0RF1RD_1RE1LF_0RB0RB_---0LG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB1LC_0LF1LD_1LE1RF_0LB0LB_---0RG_0LA1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1020_19 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LA1LA_1RF1LE_0LF---_1LA1RG_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_0RA1RA_1LF1RE_0RF---_1RA1LG_0LB1LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1020_20 : ~halts (TM_from_str "1RB0LA_1LC0RF_0LG1LD_1RE0LC_0LF1LE_1RA0RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0RG1RD_1LE0RC_0RF1RE_1LA0LE_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1020_21 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RE1LA_0RC0RC_1RF1RG_1RA1LC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1LE1RA_0LC0LC_1LF1LG_1LA1RC_---1RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1020_22 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA0LD_1LC1LF_0RB1RE_1LG1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1RA0RD_1RC1RF_0LB1LE_1RG1RC_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1020_23 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LF0LD_1RE0LE_0RB1LG_0RA1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1RF0RD_1LE0RE_0LB1RG_0LA1RF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1020_24 : ~halts (TM_from_str "1RB0LA_1LC1RF_1LD0LC_0LE0LD_1RE0RF_1RA0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_1RD0RC_0RE0RD_1LE0LF_1LA0LG_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
