(* CTL7D_2297.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2297) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2297_00 : ~halts (TM_from_str "1RB1LB_1LC1LG_1RD0LD_0RE1RF_1LB0RC_1LA0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RG_1LD0RD_0LE1LF_1RB0LC_1RA0RE_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2297_01 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LD1LD_0RA0LC_0RC0RF_0RG1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_0RD1RD_0LA0RC_0LC0LF_0LG1LB_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2297_02 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LD1LD_0RA0LC_1LA0RF_1RG0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_0RD1RD_0LA0RC_1RA0LF_1LG0RD_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2297_03 : ~halts (TM_from_str "1RB1LB_1LC1RE_1LD0LD_1RA0LC_0RF0RD_1RD1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_1RD0RD_1LA0RC_0LF0LD_1LD1LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2297_04 : ~halts (TM_from_str "1RB1LB_1LC1RE_1RB0LD_1LC0LG_1RA1RF_0RC---_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_1LB0RD_1RC0RG_1LA1LF_0LC---_1RD1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2297_05 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LD0RA_1LE0LE_0LF0LD_1RF1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_1RD0LA_1RE0RE_0RF0RD_1LF1RG_---1RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2297_06 : ~halts (TM_from_str "1RB1LB_1RC1LE_1LD0RE_0LA1LD_1RF0RD_1RG0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RE_1RD0LE_0RA1RD_1LF0LD_1LG0RF_1LB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2297_07 : ~halts (TM_from_str "1RB1LB_1RC1RD_0LD0RA_1LE1LD_0RA1LF_---0LG_0LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LD_0RD0LA_1RE1RD_0LA1RF_---0RG_0RB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2297_08 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LA_1RE0LC_0RA1RF_1RF1RG_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RA_1LE0RC_0LA1LF_1LF1LG_0LD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2297_09 : ~halts (TM_from_str "1RB1LC_0LA---_1LD0LA_1RE0LC_1RG1RF_0RD1RF_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_1RD0RA_1LE0RC_1LG1LF_0LD1LF_1LA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2297_10 : ~halts (TM_from_str "1RB1LC_0LA0LG_1LD1LB_0LE0LD_1RE0RF_1LG1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RG_1RD1RB_0RE0RD_1LE0LF_1RG1LF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2297_11 : ~halts (TM_from_str "1RB1LC_0LA0RC_1RD0LE_0RB0RC_1LF0RF_0LB0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LC_1LD0RE_0LB0LC_1RF0LF_0RB0RG_1RE---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2297_12 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LD1LG_1LE1RD_1LF1LA_0RD0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_1RD1RG_1RE1LD_1RF1RA_0LD0LG_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2297_13 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1LF_0RE0LD_1LA1RE_0LA0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD1RF_0LE0RD_1RA1LE_0RA0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2297_14 : ~halts (TM_from_str "1RB1LC_0LA1LD_1LA0LA_0RD1RE_0RG1RF_0RB1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RD_1RA0RA_0LD1LE_0LG1LF_0LB1LF_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2297_15 : ~halts (TM_from_str "1RB1LC_0LA1LD_1LA0RE_0RG1RE_0RF1LF_0LA1RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RD_1RA0LE_0LG1LE_0LF1RF_0RA1LD_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2297_16 : ~halts (TM_from_str "1RB1LC_0LA1RC_0RD---_0RG0LE_1LF0RB_1LD0RE_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LC_0LD---_0LG0RE_1RF0LB_1RD0LE_1LF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2297_17 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0RE_1RF1RE_0RB1LB_---0LG_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0LE_1LF1LE_0LB1RB_---0RG_1LC0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2297_18 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0RF_0RG1LE_0RB1RE_---1LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0LF_0LG1RE_0LB1LE_---1RB_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2297_19 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD0LG_1LA1LD_1RF1RB_---0RA_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_0RD0RG_1RA1RD_1LF1LB_---0LA_1LB1RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2297_20 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD1LG_1LA0LD_0RF---_1LA1RF_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_0RD1RG_1RA0RD_0LF---_1RA1LF_1RA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2297_21 : ~halts (TM_from_str "1RB1LC_0LA1RE_1LD0RF_1RB1LC_0RG1RF_0RB1LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_1RD0LF_1LB1RC_0LG1LF_0LB1RB_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2297_22 : ~halts (TM_from_str "1RB1LC_0LC0RF_1RB1LD_0LE0LC_1LA1RF_1RG0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LF_1LB1RD_0RE0RC_1RA1LF_1LG0LA_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2297_23 : ~halts (TM_from_str "1RB1LC_0RC0LD_1RD0RE_1LE0RB_0LF0LD_0LA0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RD_1LD0LE_1RE0LB_0RF0RD_0RA0RG_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2297_24 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LE_0LC1RF_0LB1LG_1LE0RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LD_1RA0RE_0RC1LF_0RB1RG_1RE0LB_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
