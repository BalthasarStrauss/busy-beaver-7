(* CTL7D_4714.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4714) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4714_00 : ~halts (TM_from_str "1RB1RA_1LC0LD_1RF1LD_0RA1LE_1LF0LB_1RG0RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_1LF1RD_0LA1RE_1RF0RB_1LG0LC_---0LD") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4714_01 : ~halts (TM_from_str "1RB1RA_1LC1LA_1LG0LD_1LE1LF_1RE0RA_0RE0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RA_1RG0RD_1RE1RF_1LE0LA_0LE0RC_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4714_02 : ~halts (TM_from_str "1RB1RA_1RC0LB_0RD1LC_0RE0RA_0LF0RG_1LF1LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RB_0LD1RC_0LE0LA_0RF0LG_1RF1RB_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4714_03 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LE_1LE0RG_1LE1LF_1LE0LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RE_1RE0LG_1RE1RF_1RE0RA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4714_04 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE1LD_0LE0LC_1RF1LG_1RB---_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LG_1RE1RD_0RE0RC_1LF1RG_1LB---_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4714_05 : ~halts (TM_from_str "1RB1RC_1LC---_0RC1RD_0RA0RE_1LF1RE_1LC1LG_1RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_0LC1LD_0LA0LE_1RF1LE_1RC1RG_1LG0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4714_06 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD1RA_0RB1LE_0LC0LD_0RG1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD1LA_0LB1RE_0RC0RD_0LG1LA_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4714_07 : ~halts (TM_from_str "1RB1RC_1RC0LE_1LD1RA_0RC0LD_0LD1LF_0LG1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RE_1RD1LA_0LC0RD_0RD1RF_0RG1RE_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4714_08 : ~halts (TM_from_str "1RB1RD_1LC0LD_0LD0LB_1RE1LG_0RA0RF_1RA---_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RD_0RD0RB_1LE1RG_0LA0LF_1LA---_1LG0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4714_09 : ~halts (TM_from_str "1RB1RD_1LC1LD_0LB1LA_1RF1RE_1LB0RE_1RG1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RD_0RB1RA_1LF1LE_1RB0LE_1LG1LF_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4714_10 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LD_1LF1RF_0RC0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RD_1RF1LF_0LC0RG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4714_11 : ~halts (TM_from_str "1RB1RE_1LC0RF_---0LD_1RE0LB_1LF1RA_1RA0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_---0RD_1LE0RB_1RF1LA_1LA0RG_1RF1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4714_12 : ~halts (TM_from_str "1RB1RE_1RC1LF_1LD0RE_0LE0LD_1LB1RA_0LG0LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RF_1RD0LE_0RE0RD_1RB1LA_0RG0RB_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4714_13 : ~halts (TM_from_str "1RB1RE_1RC1RG_1RD1LC_0LC1RA_0RC0LF_0RA1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_1LD1RC_0RC1LA_0LC0RF_0LA1RF_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4714_14 : ~halts (TM_from_str "1RB1RF_0LC0RC_0RG1LD_1LE0LC_1RA0RD_---1RA_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LC_0LG1RD_1RE0RC_1LA0LD_---1LA_1RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4714_15 : ~halts (TM_from_str "1RB1RF_1LC0RA_---1LD_1LE1LB_0RF1RB_1RA0LG_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_---1RD_1RE1RB_0LF1LB_1LA0RG_0LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4714_16 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LE0LD_0LC0LE_0RF1LC_1RA1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RE0RD_0RC0RE_0LF1RC_1LA1LG_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4714_17 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LE0LD_0LC0RD_0RF1LC_1RA1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RE0RD_0RC0LD_0LF1RC_1LA1LG_1RB---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4714_18 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LA1LC_---1RE_1RG0LF_0RE1LF_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_1RA1RC_---1LE_1LG0RF_0LE1RF_1LB1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4714_19 : ~halts (TM_from_str "1RB1RF_1LC1RF_0LD0LC_1RE1LD_0RB1RE_1RA1LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_0RD0RC_1LE1RD_0LB1LE_1LA1RG_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4714_20 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD1RG_1LE1LD_0RF0LE_1LE1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LE_1RD1LG_1RE1RD_0LF0RE_1RE1LA_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4714_21 : ~halts (TM_from_str "1RB1RG_0RC1LE_1RD1RC_1LB0LA_1LF0LC_---1LD_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RE_1LD1LC_1RB0RA_1RF0RC_---1RD_0LA0RE") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4714_22 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD1LB_0RA1RE_1RF1RD_0LB---_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD1RB_0LA1LE_1LF1LD_0RB---_0RB0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4714_23 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LD1RC_0RC1LE_1LF0LD_1RA0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_1RD1LC_0LC1RE_1RF0RD_1LA0LE_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4714_24 : ~halts (TM_from_str "1RB1RG_1RC0LD_0RD1RB_1LE1LF_1LC0RA_0RC1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_0LD1LB_1RE1RF_1RC0LA_0LC1RD_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
