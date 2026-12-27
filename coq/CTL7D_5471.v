(* CTL7D_5471.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5471) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5471_00 : ~halts (TM_from_str "1RB0RE_1LC1RA_1RB1LD_1LB1LC_0LG1RF_1RE0LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1LB1RD_1RB1RC_0RG1LF_1LE0RC_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5471_01 : ~halts (TM_from_str "1RB0RE_1RC1RC_1LD0RC_1LF0LE_0RB1RE_0LD1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LC_1RD0LC_1RF0RE_0LB1LE_0RD1RG_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5471_02 : ~halts (TM_from_str "1RB0RF_0LC0RE_0RA1LD_1LB0LE_1LG1LC_1LE1RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LE_0LA1RD_1RB0RE_1RG1RC_1RE1LF_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5471_03 : ~halts (TM_from_str "1RB0RF_0LC0RF_1LG1LD_0RD0LE_1LF---_1RA0LB_0LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LF_1RG1RD_0LD0RE_1RF---_1LA0RB_0RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5471_04 : ~halts (TM_from_str "1RB0RF_0LC1LB_0RD1LD_1RE0LD_1LG0LA_0RG---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RB_0LD1RD_1LE0RD_1RG0RA_0LG---_1LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5471_05 : ~halts (TM_from_str "1RB0RF_0RC1RA_1LD0RG_0LE1RA_0RB1LE_1LF1LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LA_1RD0LG_0RE1LA_0LB1RE_1RF1RD_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5471_06 : ~halts (TM_from_str "1RB0RF_0RC1RF_1RD0LA_1LE0LG_0RB0LD_1RC---_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LF_1LD0RA_1RE0RG_0LB0RD_1LC---_0RD0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5471_07 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LD0LC_1LE0LB_1LA1LG_0RE0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RD0RC_1RE0RB_1RA1RG_0LE0LE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5471_08 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RE0LD_0LB1LG_1RB0RC_0LF1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0LE0RD_0RB1RG_1LB0LC_0RF1LA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5471_09 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RD1LC_0RA0LE_0LC1LD_0RG---_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LD1RC_0LA0RE_0RC1RD_0LG---_1LF1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5471_10 : ~halts (TM_from_str "1RB0RF_1LC1LF_0RA1RD_0RC1LE_0LD0LE_1RA1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RF_0LA1LD_0LC1RE_0RD0RE_1LA1RG_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5471_11 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LG0LD_1RE1LE_1LF0LC_1LA0RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RG0RD_1LE1RE_1RF0RC_1RA0LF_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5471_12 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RD0LD_1LE1LG_1LF---_1LA0RF_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0LD0RD_1RE1RG_1RF---_1RA0LF_0LG0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5471_13 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LA0LD_1RE1LG_1LF---_1LA0RF_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RA0RD_1LE1RG_1RF---_1RA0LF_1RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5471_14 : ~halts (TM_from_str "1RB0RF_1LC1RC_0LF0LD_1RE1LB_1RA0RE_1LG1RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LC_0RF0RD_1LE1RB_1LA0LE_1RG1LD_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5471_15 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LG0LD_1LE1LD_0RB0LC_1RA0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_1RG0RD_1RE1RD_0LB0RC_1LA0RA_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5471_16 : ~halts (TM_from_str "1RB0RF_1RC---_0LD0LE_0RA0LC_1LD1RF_1RG1RE_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_0RD0RE_0LA0RC_1RD1LF_1LG1LE_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5471_17 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LD---_0LD1LE_0LE1RA_0RF0RG_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RD_1RD---_0RD1RE_0RE1LA_0LF0LG_0RB0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5471_18 : ~halts (TM_from_str "1RB0RG_0RC0LF_0RD1RF_1LE---_0LE1RA_1LF1LE_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_0LD1LF_1RE---_0RE1LA_1RF1RE_0LB0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5471_19 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD---_0LD1RE_1RB1LA_1LF0RA_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD---_0RD1LE_1LB1RA_1RF0LA_1LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5471_20 : ~halts (TM_from_str "1RB0RG_0RC1LB_1LD0LA_0LE---_0RE1RF_1LG0RB_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RB_1RD0RA_0RE---_0LE1LF_1RG0LB_0RD1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5471_21 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LB1RC_1LB0LE_0LA1LF_---0LG_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_1RB1LC_1RB0RE_0RA1RF_---0RG_0LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5471_22 : ~halts (TM_from_str "1RB0RG_0RC1RE_0RD---_0RE0RG_1LF1LD_0LF1RA_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LE_0LD---_0LE0LG_1RF1RD_0RF1LA_1RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5471_23 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RB0LD_0LE0LB_0RF1LD_0RB---_1LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1LB0RD_0RE0RB_0LF1RD_0LB---_1RG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5471_24 : ~halts (TM_from_str "1RB0RG_1LC0RB_1LE0RD_0LF1LA_0LC0LD_1RA1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LB_1RE0LD_0RF1RA_0RC0RD_1LA1RD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
