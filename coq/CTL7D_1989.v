(* CTL7D_1989.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1989) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1989_00 : ~halts (TM_from_str "1RB0LD_0RC---_0RD1LG_1LE0LC_1RF1LE_1LC0RE_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_0LD1RG_1RE0RC_1LF1RE_1RC0LE_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1989_01 : ~halts (TM_from_str "1RB0LD_0RC0LB_1LD0LA_0LE1RG_0RF0LC_1RA---_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RB_1RD0RA_0RE1LG_0LF0RC_1LA---_0LE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1989_02 : ~halts (TM_from_str "1RB0LD_0RC0LB_1LD1RC_1RE1LF_1RG0LA_1RD1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RB_1RD1LC_1LE1RF_1LG0RA_1LD1RA_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1989_03 : ~halts (TM_from_str "1RB0LD_0RC0LB_1RD1RE_1LB1LD_1RA0RF_---1RG_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RB_1LD1LE_1RB1RD_1LA0LF_---1LG_0RC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1989_04 : ~halts (TM_from_str "1RB0LD_0RC0LF_1RD1LF_1LE1RG_1LA0LE_1RA0RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RF_1LD1RF_1RE1LG_1RA0RE_1LA0LF_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1989_05 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD---_1LA0RF_1RB0RF_0LG0LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD---_1RA0LF_1LB0LF_0RG0RD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1989_06 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD0RB_1LA0LC_1RF0RD_0RG1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD0LB_1RA0RC_1LF0LD_0LG1LD_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1989_07 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD0RF_1LA0LA_1LB0LA_1RG1LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD0LF_1RA0RA_1RB0RA_1LG1RA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1989_08 : ~halts (TM_from_str "1RB0LD_0RC0RE_1LD1RF_1LA0LA_1RB0LA_1LA1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1RD1LF_1RA0RA_1LB0RA_1RA1LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1989_09 : ~halts (TM_from_str "1RB0LD_0RC0RE_1RD1LE_1LC0LC_1RB0LF_0RD1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LE_1LD1RE_1RC0RC_1LB0RF_0LD1RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1989_10 : ~halts (TM_from_str "1RB0LD_0RC0RG_0LD---_1RE0LE_0RF1LD_1LC1RA_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LG_0RD---_1LE0RE_0LF1RD_1RC1LA_1RA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1989_11 : ~halts (TM_from_str "1RB0LD_0RC1RB_1LD1RC_0LE1LF_1RB1LE_1RF1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1RD1LC_0RE1RF_1LB1RE_1LF1RG_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1989_12 : ~halts (TM_from_str "1RB0LD_0RC1RB_1RD0RA_1RE1LF_0LD0RG_1LA1LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1LD0LA_1LE1RF_0RD0LG_1RA1RD_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1989_13 : ~halts (TM_from_str "1RB0LD_0RC1RC_1LA1RE_1LA1LD_0RG1RF_0RG1LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LC_1RA1LE_1RA1RD_0LG1LF_0LG1RG_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1989_14 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD---_1LA0LA_0LF0RG_0RA0RE_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD---_1RA0RA_0RF0LG_0LA0LE_0RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1989_15 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD---_1LA0LA_1LE0RF_1LD0RG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD---_1RA0RA_1RE0LF_1RD0LG_0RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1989_16 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0LG_1LA1RC_1LE0RF_0LB1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD0RG_1RA1LC_1RE0LF_0RB1LB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1989_17 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RG_1LA0LA_1LE0RF_1RB1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LG_1RA0RA_1RE0LF_1LB1LB_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1989_18 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD1RC_1RE1LA_0RB1LC_1LE0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1RD1LC_1LE1RA_0LB1RC_1RE0LG_---0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1989_19 : ~halts (TM_from_str "1RB0LD_1LC0LD_1RD1LB_1RG1RE_0RG1RF_---0RC_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RD_1LD1RB_1LG1LE_0LG1LF_---0LC_0LA0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1989_20 : ~halts (TM_from_str "1RB0LD_1LC0LF_0RA1RD_1LE1LA_1RA1RE_0RC1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RF_0LA1LD_1RE1RA_1LA1LE_0LC1LG_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1989_21 : ~halts (TM_from_str "1RB0LD_1LC0LG_1LD0LB_0RE1RD_1LB1RF_1LA1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RG_1RD0RB_0LE1LD_1RB1LF_1RA1LF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1989_22 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RD1LC_1RA1LE_1RB1LF_1LG0LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1LD1RC_1LA1RE_1LB1RF_1RG0RA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1989_23 : ~halts (TM_from_str "1RB0LD_1LC0RB_0RF0LD_1LE1LG_0LC1RA_1LG1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LB_0LF0RD_1RE1RG_0RC1LA_1RG1LB_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1989_24 : ~halts (TM_from_str "1RB0LD_1LC0RD_---0RD_1RF0LE_1LD0LG_1RB1LA_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LD_---0LD_1LF0RE_1RD0RG_1LB1RA_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
