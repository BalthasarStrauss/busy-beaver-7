(* CTL7D_3635.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3635) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3635_00 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LG_1RG0LE_1LF0RG_0LB---_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RG_1LG0RE_1RF0LG_0RB---_0LC1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3635_01 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_1LE1RD_1RA1LC_1RG0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RE_1RE1LD_1LA1RC_1LG0LC_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3635_02 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RD_0LC0LE_1LC1LG_---0RE_1RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LD_0RC0RE_1RC1RG_---0LE_1LF1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3635_03 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD0RG_1RB1LE_0RB1LC_1RA0LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD0LG_1LB1RE_0LB1RC_1LA0RC_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3635_04 : ~halts (TM_from_str "1RB1LD_1RC0RG_0LC1LA_1RE0LF_---0RD_1RA1LF_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_0RC1RA_1LE0RF_---0LD_1LA1RF_1LE1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3635_05 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LG_0LA1LE_1LF---_0LB0LB_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RG_0RA1RE_1RF---_0RB0RB_0RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3635_06 : ~halts (TM_from_str "1RB1LD_1RC1LB_0RD0RG_1LE0RD_0LF---_1LB0LD_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_0LD0LG_1RE0LD_0RF---_1RB0RD_1RG0RA") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3635_07 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LD1LD_1LA0LA_0RG1RF_0RB1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RD1RD_1RA0RA_0LG1LF_0LB1LF_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3635_08 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0RE_0LA0LB_0LA1RF_1RG0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA0LE_0RA0RB_0RA1LF_1LG0RC_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3635_09 : ~halts (TM_from_str "1RB1LD_1RC1RG_1RD0LF_0LE0RA_1LF1LA_0LA0RC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1LD0RF_0RE0LA_1RF1RA_0RA0LC_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3635_10 : ~halts (TM_from_str "1RB1LE_0LC---_0RF1RD_1LA1RF_0LB0LA_1RC0LG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_0LF1LD_1RA1LF_0RB0RA_1LC0RG_0RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3635_11 : ~halts (TM_from_str "1RB1LE_0LC0LB_1RC1LD_0RA1RF_1LB1RG_---0RE_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RB_1LC1RD_0LA1LF_1RB1LG_---0LE_1RA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3635_12 : ~halts (TM_from_str "1RB1LE_0LC0RE_1RD1LC_0RG1RA_1RF0LA_1LC0RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LE_1LD1RC_0LG1LA_1LF0RA_1RC0LD_---1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3635_13 : ~halts (TM_from_str "1RB1LE_0LC0RF_1RD1LD_1LC0RA_0LE1LC_1RG0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_1LD1RD_1RC0LA_0RE1RC_1LG0RG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3635_14 : ~halts (TM_from_str "1RB1LE_0LC0RG_---1RD_1LA0LF_1RC0LA_1RG1LD_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LG_---1LD_1RA0RF_1LC0RA_1LG1RD_1LB1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3635_15 : ~halts (TM_from_str "1RB1LE_0LC1RG_0RC1RD_1RE0RD_1LA0LF_1LE1LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LG_0LC1LD_1LE0LD_1RA0RF_1RE1RC_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3635_16 : ~halts (TM_from_str "1RB1LE_0RC---_1LD0LC_1RA1RF_1LC0RD_0RG1RE_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD0RC_1LA1LF_1RC0LD_0LG1LE_1RE0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3635_17 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD0LF_0RA0RC_0LA0RB_1LF1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD0RF_0LA0LC_0RA0LB_1RF1RG_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3635_18 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1LG_1LA1RF_0RF---_1LC1RG_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1RG_1RA1LF_0LF---_1RC1LG_0RC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3635_19 : ~halts (TM_from_str "1RB1LE_0RC1LE_1RD1LC_1LB0RC_1LF0LG_---0LG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RE_1LD1RC_1RB0LC_1RF0RG_---0RG_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3635_20 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LB_1RE0RD_1LB0LF_0RG1LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RB_1LE0LD_1RB0RF_0LG1RA_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3635_21 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD1RF_1RE0RD_0LB0LE_1LG1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD1LF_1LE0LD_0RB0RE_1RG1RA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3635_22 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA---_0LF0LG_1LA1LF_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA---_0RF0RG_1RA1RF_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3635_23 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD0RE_0LA---_1RF0LG_0LA1RB_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD0LE_0RA---_1LF0RG_0RA1LB_1RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3635_24 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD1RB_1LA---_1LA1LG_1RE0RC_0LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD1LB_1RA---_1RA1RG_1LE0LC_0RE1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
