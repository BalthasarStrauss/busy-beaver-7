(* CTL7D_1985.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1985) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1985_00 : ~halts (TM_from_str "1RB0LA_0RC1LB_0LD1RD_0RE0RA_1LF---_1LG0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RB_0RD1LD_0LE0LA_1RF---_1RG0RG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1985_01 : ~halts (TM_from_str "1RB0LA_0RC1LC_1LD1RF_1LE0LE_1RB0LD_0RG0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RC_1RD1LF_1RE0RE_1LB0RD_0LG0LA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1985_02 : ~halts (TM_from_str "1RB0LA_0RC1RC_1RD1RF_1LE1RB_1LA1LE_1RG0LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LC_1LD1LF_1RE1LB_1RA1RE_1LG0RB_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1985_03 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA1RG_0RF---_1RA0RG_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LD_0RD1LE_1RA1LG_0LF---_1LA0LG_0LD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1985_04 : ~halts (TM_from_str "1RB0LA_1LC0RD_---0LD_0LE0LB_1RF1LF_0RA0LG_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_---0RD_0RE0RB_1LF1RF_0LA0RG_1RF0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1985_05 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LG0LD_1LA1RF_1RD1RC_1RE---_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RG0RD_1RA1LF_1LD1LC_1LE---_0LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1985_06 : ~halts (TM_from_str "1RB0LA_1LC1LG_---0LD_1RE0LE_1RF1LC_1LB0LG_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RG_---0RD_1LE0RE_1LF1RC_1RB0RG_0LA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1985_07 : ~halts (TM_from_str "1RB0LA_1LC1RD_1LG1RD_0RB1LE_---0LF_1RD0LD_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1RG1LD_0LB1RE_---0RF_1LD0RD_0LA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1985_08 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RE1LA_0RC0RC_1RF1RG_1RA1LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1LE1RA_0LC0LC_1LF1LG_1LA1RC_---0RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1985_09 : ~halts (TM_from_str "1RB0LA_1LC1RG_1RD0LC_1LE0RB_---0LF_1LC0LE_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LG_1LD0RC_1RE0LB_---0RF_1RC0RE_1LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1985_10 : ~halts (TM_from_str "1RB0LA_1RC---_0LD1RG_1LA0RE_0RF0LC_1LC1LB_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0RD1LG_1RA0LE_0LF0RC_1RC1RB_1LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1985_11 : ~halts (TM_from_str "1RB0LA_1RC0LA_1LC0RD_1RF0LE_1LB1RG_1RE1RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RA_1RC0LD_1LF0RE_1RB1LG_1LE1LC_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1985_12 : ~halts (TM_from_str "1RB0LA_1RC0LB_0RD0RG_1LE1RF_1LA0RE_1LB0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RB_0LD0LG_1RE1LF_1RA0LE_1RB0LE_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1985_13 : ~halts (TM_from_str "1RB0LA_1RC0LD_0RD1RB_0LE0RA_1LF1RG_0LB1LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_0LD1LB_0RE0LA_1RF1LG_0RB1RE_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1985_14 : ~halts (TM_from_str "1RB0LA_1RC0LG_0RD---_0RE0LG_1RF0RA_1LD0RG_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RG_0LD---_0LE0RG_1LF0LA_1RD0LG_1RF0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1985_15 : ~halts (TM_from_str "1RB0LA_1RC0LG_1LD1RF_1LE0LD_1LB0RA_1LF1RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RG_1RD1LF_1RE0RD_1RB0LA_1RF1LE_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1985_16 : ~halts (TM_from_str "1RB0LA_1RC0LG_1RD0RB_0RE0RG_1LF---_1LG1LB_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RG_1LD0LB_0LE0LG_1RF---_1RG1RB_1LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1985_17 : ~halts (TM_from_str "1RB0LA_1RC1LA_1RD---_1LE1RB_1LF0LE_1RG1LF_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RA_1LD---_1RE1LB_1RF0RE_1LG1RF_1LD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1985_18 : ~halts (TM_from_str "1RB0LA_1RC1RA_1LD1RB_1LE0LD_0RE0LF_1RF1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LA_1RD1LB_1RE0RD_0LE0RF_1LF1LG_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1985_19 : ~halts (TM_from_str "1RB0LB_0LC1LE_0RF0LD_1LA1RC_1LG1LC_1LC1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RE_0LF0RD_1RA1LC_1RG1RC_1RC1LF_---1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1985_20 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD0RE_1RE1RC_0LA1LE_1LG0RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RF_1RD0LE_1LE1LC_0RA1RE_1RG0LF_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1985_21 : ~halts (TM_from_str "1RB0LB_0RC0RA_1RD1LC_1RE1LF_1LC1LB_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LA_1LD1RC_1LE1RF_1RC1RB_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1985_22 : ~halts (TM_from_str "1RB0LB_0RC1LA_1LD0LE_0LA---_1RE0RF_0RG0RD_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RA_1RD0RE_0RA---_1LE0LF_0LG0LD_0RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1985_23 : ~halts (TM_from_str "1RB0LB_0RC1LB_1RD1RE_1LE---_0RB0LF_1LG0LC_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RB_1LD1LE_1RE---_0LB0RF_1RG0RC_0RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1985_24 : ~halts (TM_from_str "1RB0LB_0RC1LF_0LD---_1RE0LG_0RF0RA_1LG1RE_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_0RD---_1LE0RG_0LF0LA_1RG1LE_1RD0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
