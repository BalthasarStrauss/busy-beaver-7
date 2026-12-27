(* CTL7D_4988.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4988) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4988_00 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LD0LB_1RA1LG_1LB1RE_0RA1RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1RD0RB_1LA1RG_1RB1LE_0LA1LB_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4988_01 : ~halts (TM_from_str "1RB1LE_1LC0RF_1LD0LB_1RE1LG_1LB1RE_0RA0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_1RD0RB_1LE1RG_1RB1LE_0LA0RF_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4988_02 : ~halts (TM_from_str "1RB1LE_1LC1LF_1LA0RD_1RB1RC_1LF0LC_0LA0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RF_1RA0LD_1LB1LC_1RF0RC_0RA0RG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4988_03 : ~halts (TM_from_str "1RB1LE_1LC1LG_0RD0LB_1LB1RE_1RF0RD_0RA1LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RG_0LD0RB_1RB1LE_1LF0LD_0LA1RD_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4988_04 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LG1LD_1RE0LC_---1RF_0RB1LC_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_1RG1RD_1LE0RC_---1LF_0LB1RC_0LE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4988_05 : ~halts (TM_from_str "1RB1LE_1LC1RE_---0LD_1LA0RC_1RF0LG_1LD0RE_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LE_---0RD_1RA0LC_1LF0RG_1RD0LE_1RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4988_06 : ~halts (TM_from_str "1RB1LE_1LC1RF_0RB0RD_1LG0LE_0LC1LD_1RA0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_0LB0LD_1RG0RE_0RC1RD_1LA0LC_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4988_07 : ~halts (TM_from_str "1RB1LE_1LC1RG_1RF1LD_1RA0RA_1LF0LB_1LA0RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_1LF1RD_1LA0LA_1RF0RB_1RA0LC_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4988_08 : ~halts (TM_from_str "1RB1LE_1LC1RG_1RF1LD_1RA1LF_1LF0LB_1LA0RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_1LF1RD_1LA1RF_1RF0RB_1RA0LC_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4988_09 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0LA_1LA0RC_1LF1LC_0LA0LG_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0RA_1RA0LC_1RF1RC_0RA0RG_0RD0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4988_10 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RF_1LE0RG_1LF0LF_1RC0LE_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0LF_1RE0LG_1RF0RF_1LC0RE_0LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4988_11 : ~halts (TM_from_str "1RB1LE_1RC0LC_0LD1LC_1RD1LA_1LB0RF_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_0RD1RC_1LD1RA_1RB0LF_1LG1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4988_12 : ~halts (TM_from_str "1RB1LE_1RC0LE_1LD0RE_---0LC_1LF1RG_0LA1LF_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RE_1RD0LE_---0RC_1RF1LG_0RA1RF_0LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4988_13 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD0RB_0RE1LE_1RB0LA_0RC1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD0LB_0LE1RE_1LB0RA_0LC1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4988_14 : ~halts (TM_from_str "1RB1LE_1RC0RA_1LD1RF_1LD1RA_1LF0LA_1RG0LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1RD1LF_1RD1LA_1RF0RA_1LG0RB_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4988_15 : ~halts (TM_from_str "1RB1LE_1RC0RF_0LD0RE_0LA0RE_1LA0RG_1LD1RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_0RD0LE_0RA0LE_1RA0LG_1RD1LB_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4988_16 : ~halts (TM_from_str "1RB1LE_1RC0RF_0LD0RE_1RA1LD_1RD1LB_---0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_0RD0LE_1LA1RD_1LD1RB_---0RG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4988_17 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1LF_---0LA_1LA0LG_1LG1RB_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD1RF_---0RA_1RA0RG_1RG1LB_0RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4988_18 : ~halts (TM_from_str "1RB1LE_1RC0RF_1RD0RD_0LA0LE_1LG0RB_1RE---_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1LD0LD_0RA0RE_1RG0LB_1LE---_0RD1RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4988_19 : ~halts (TM_from_str "1RB1LE_1RC0RG_1RD0RD_0LA1RF_1RC0LE_0RG---_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1LD0LD_0RA1LF_1LC0RE_0LG---_1RD0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4988_20 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RG_---0LA_0LF1RD_1RA0LB_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RC_1RD0LG_---0RA_0RF1LD_1LA0RB_1RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4988_21 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LD0RB_0RE1LE_0RF0LA_1LG0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RD_1RD0LB_0LE1RE_0LF0RA_1RG0RF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4988_22 : ~halts (TM_from_str "1RB1LE_1RC1LD_1RD0RB_1RE---_1LF1RC_1LG0LF_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RD_1LD0LB_1LE---_1RF1LC_1RG0RF_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4988_23 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0RB_---1LA_0RC0LG_1RA1LC_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1RD0LB_---1RA_0LC0RG_1LA1RC_1RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4988_24 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0RB_---1LA_0RE0RB_0LG1LC_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1RD0LB_---1RA_0LE0LB_0RG1RC_1RB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
