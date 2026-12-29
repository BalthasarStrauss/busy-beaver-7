(* CTL7D_6820.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6820) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6820_00 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RA0RD_0LG0LE_1RF0RG_0RE---_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LA0LD_0RG0RE_1LF0LG_0LE---_0LB0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6820_01 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RA1RD_0RB0LE_0LD1RF_0RG---_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LA1LD_0LB0RE_0RD1LF_0LG---_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6820_02 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RA1RD_0RB0LE_0LD1RF_1LE0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LA1LD_0LB0RE_0RD1LF_1RE0LG_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6820_03 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RD0RE_1RE1RA_0RF0LC_0RB0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LD0LE_1LE1LA_0LF0RC_0LB0RG_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6820_04 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RD1RE_0LG0LC_1LA0RF_---0RG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LD1LE_0RG0RC_1RA0LF_---0LG_0LB0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6820_05 : ~halts (TM_from_str "1RB1RA_1LC1LA_1LD0LC_0LE0RF_1RF---_0RG0LB_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RA_1RD0RC_0RE0LF_1LF---_0LG0RB_1LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6820_06 : ~halts (TM_from_str "1RB1RA_1LC1LD_0RA1LB_0LF1RE_0RG0RD_0LC0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RD_0LA1RB_0RF1LE_0LG0LD_0RC0LB_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6820_07 : ~halts (TM_from_str "1RB1RA_1RC0RB_0LD0RD_---1LE_1LA1LF_0LE1LG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_0RD0LD_---1RE_1RA1RF_0RE1RG_1LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6820_08 : ~halts (TM_from_str "1RB1RA_1RC0RC_1LD1RB_1RF0LE_0RC0LD_1RG0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LC_1RD1LB_1LF0RE_0LC0RD_1LG0LE_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6820_09 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD---_1RA1LE_1RF0LD_0RD0RG_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD---_1LA1RE_1LF0RD_0LD0LG_1RG0RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6820_10 : ~halts (TM_from_str "1RB1RA_1RC0RG_0LD0RF_1RE0RE_1LE0LA_1RB0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_0RD0LF_1LE0LE_1RE0RA_1LB0LB_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6820_11 : ~halts (TM_from_str "1RB1RA_1RC0RG_0RD---_1RE1RB_1LF0LF_0RD1LE_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_0LD---_1LE1LB_1RF0RF_0LD1RE_1LA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6820_12 : ~halts (TM_from_str "1RB1RA_1RC0RG_0RD---_1RE1RB_1LF0LF_0RD1LE_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_0LD---_1LE1LB_1RF0RF_0LD1RE_1LA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6820_13 : ~halts (TM_from_str "1RB1RB_1LA1RC_1LD0LG_1LE1LD_1RF0LC_1LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RA1LC_1RD0RG_1RE1RD_1LF0RC_1RG1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6820_14 : ~halts (TM_from_str "1RB1RB_1LC0LF_---1LD_1LE1LD_1RF1LG_0RA1RF_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RF_---1RD_1RE1RD_1LF1RG_0LA1LF_0RD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6820_15 : ~halts (TM_from_str "1RB1RB_1LC0LF_---1RD_1LE1LD_1RF0LB_1RE0RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RF_---1LD_1RE1RD_1LF0RB_1LE0LG_1LA1RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6820_16 : ~halts (TM_from_str "1RB1RB_1LC0LG_1LD1LC_1RE1LF_0RA1RE_0LC0LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RG_1RD1RC_1LE1RF_0LA1LE_0RC0RB_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6820_17 : ~halts (TM_from_str "1RB1RB_1LC0RA_---1LD_1LE1LD_1RF1LG_0RA1RF_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_---1RD_1RE1RD_1LF1RG_0LA1LF_0RD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6820_18 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD1LC_1RE1LF_0RA1RE_0LC1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD1RC_1LE1RF_0LA1LE_0RC1RG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6820_19 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD1LC_1RE1LG_---1RF_0RA1RE_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD1RC_1LE1RG_---1LF_0LA1LE_0RC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6820_20 : ~halts (TM_from_str "1RB1RB_1LC0RA_1RD0LC_0RE---_1LB1RF_0RG1RB_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1LD0RC_0LE---_1RB1LF_0LG1LB_0LC1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6820_21 : ~halts (TM_from_str "1RB1RB_1LC1RA_1LD0LD_1LE0LC_1RF0RG_1RB0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LA_1RD0RD_1RE0RC_1LF0LG_1LB0LE_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6820_22 : ~halts (TM_from_str "1RB1RB_1LC1RF_0LC0LD_1RE1LG_1LA---_0RF0RB_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_0RC0RD_1LE1RG_1RA---_0LF0LB_1RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6820_23 : ~halts (TM_from_str "1RB1RB_1RC0RA_0LD0LG_1LE1LD_1RF0LC_1LA1RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_0RD0RG_1RE1RD_1LF0RC_1RA1LF_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6820_24 : ~halts (TM_from_str "1RB1RB_1RC0RA_0LD1LG_1LE1LD_1RF0LC_0RA1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_0RD1RG_1RE1RD_1LF0RC_0LA1LF_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
