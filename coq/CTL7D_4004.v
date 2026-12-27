(* CTL7D_4004.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4004) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4004_00 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LD1LC_0LE0LB_1RF1LF_1RB---_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LA_1RD1RC_0RE0RB_1LF1RF_1LB---_0RE1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4004_01 : ~halts (TM_from_str "1RB0RG_0LC0RE_1LF1RD_1LE---_0RF0LB_1RA0LB_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LE_1RF1LD_1RE---_0LF0RB_1LA0RB_0LA1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4004_02 : ~halts (TM_from_str "1RB0RG_0RC---_1RD0LD_0RE1LA_1LF0RG_1RF1LG_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1LD0RD_0LE1RA_1RF0LG_1LF1RG_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4004_03 : ~halts (TM_from_str "1RB0RG_1LB1LC_1LD1RA_0LE0LD_1RF0RG_1RE---_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB1RC_1RD1LA_0RE0RD_1LF0LG_1LE---_0RB1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4004_04 : ~halts (TM_from_str "1RB0RG_1LC0LD_0RB1LA_1RE0LC_1RF---_1RA0LD_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_0LB1RA_1LE0RC_1LF---_1LA0RD_1LD0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4004_05 : ~halts (TM_from_str "1RB0RG_1LC0LG_1LE1LD_1LC0LA_1RF---_0LC1RG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RG_1RE1RD_1RC0RA_1LF---_0RC1LG_1RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4004_06 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LF0LD_1LE0LC_0LC0LE_1RA0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RF0RD_1RE0RC_0RC0RE_1LA0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4004_07 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LG1LD_0LE0RC_0RF1RC_1LA---_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RG1RD_0RE0LC_0LF1LC_1RA---_0RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4004_08 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RB0RD_1RF1LE_0LD0LE_1RC0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1LB0LD_1LF1RE_0RD0RE_1LC0RE_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4004_09 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RB0RD_1RF1LE_0LD0LE_1RC0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1LB0LD_1LF1RE_0RD0RE_1LC0RE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4004_10 : ~halts (TM_from_str "1RB0RG_1LC0RB_0LD0LC_1RE0LF_0RF0LF_1RA0LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LB_0RD0RC_1LE0RF_0LF0RF_1LA0RD_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4004_11 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LD_1RA0LC_1RF1LG_1RB0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RD_1LA0RC_1LF1RG_1LB0LF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4004_12 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD1LC_1LE0LB_1RF0LD_1LC0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD1RC_1RE0RB_1LF0RD_1RC0LA_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4004_13 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LF1LD_1RB1LD_---1RF_1RA1LA_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RF1RD_1LB1RD_---1LF_1LA1RA_0LD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4004_14 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RB0LD_1RD0LE_0LC1LB_1RA1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LB0RD_1LD0RE_0RC1RB_1LA1LF_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4004_15 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RE0LD_1LC0LC_1RA0RC_1LG0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LE0RD_1RC0RC_1LA0LC_1RG0RC_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4004_16 : ~halts (TM_from_str "1RB0RG_1LC1LB_---0LD_1LE0LE_1LF0LF_1RA1RB_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_---0RD_1RE0RE_1RF0RF_1LA1LB_1LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4004_17 : ~halts (TM_from_str "1RB0RG_1LC1LB_0RG0LD_1RE0LC_1RF---_1RA0RC_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_0LG0RD_1LE0RC_1LF---_1LA0LC_0LE1RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4004_18 : ~halts (TM_from_str "1RB0RG_1LC1LC_0LD0LC_1RE0LB_1LE1RF_0RD0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RC_0RD0RC_1LE0RB_1RE1LF_0LD0LA_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4004_19 : ~halts (TM_from_str "1RB0RG_1LC1LD_1LD0LD_1LE0LC_1RF1RC_---0RA_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_1RD0RD_1RE0RC_1LF1LC_---0LA_0LD1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4004_20 : ~halts (TM_from_str "1RB0RG_1LC1LE_1LG1RD_0RC1LE_---0LF_1RD0LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RE_1RG1LD_0LC1RE_---0RF_1LD0RD_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4004_21 : ~halts (TM_from_str "1RB0RG_1LC1LF_1LF1RD_0RC0LE_---0RF_1LA0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RF_1RF1LD_0LC0RE_---0LF_1RA0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4004_22 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RB0LD_1RA0LC_1LB0RF_1RA1RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1LB0RD_1LA0RC_1RB0LF_1LA1LB_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4004_23 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD0LC_0LE0LF_1RE0RF_1RA0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD0RC_0RE0RF_1LE0LF_1LA0RD_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4004_24 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA0RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA0LF_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
