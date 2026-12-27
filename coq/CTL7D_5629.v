(* CTL7D_5629.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5629) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5629_00 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LD1LB_1LE0LG_1LA0RE_1RD1LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RD1RB_1RE0RG_1RA0LE_1LD1RD_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5629_01 : ~halts (TM_from_str "1RB0LF_1LC1RF_0RA0LD_1LE---_1LA0RF_1LG0LB_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_0LA0RD_1RE---_1RA0LF_1RG0RB_0RC0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5629_02 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0RA_1LF0LC_1LC1RE_0RB1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0LA_1RF0RC_1RC1LE_0LB1RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5629_03 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0LE_0LA1LD_1RG1LF_0RA1LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0RE_0RA1RD_1LG1RF_0LA1RE_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5629_04 : ~halts (TM_from_str "1RB0LF_1RC1RB_1LD0RG_0RB1LE_0RA1LA_1RD0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_1RD0LG_0LB1RE_0LA1RA_1LD0RE_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5629_05 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD0RA_1LE---_0RC0LF_1LA1LD_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD0LA_1RE---_0LC0RF_1RA1RD_0RE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5629_06 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RF1LD_1LE1LA_0RF0LC_---0RB_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_0LF1RD_1RE1RA_0LF0RC_---0LB_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5629_07 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD0LC_0RB0LF_1RB0RE_1LA---_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RD0RC_0LB0RF_1LB0LE_1RA---_1LG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5629_08 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF0LD_1LE0RD_0RB1LA_1LA---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF0RD_1RE0LD_0LB1RA_1RA---_1RD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5629_09 : ~halts (TM_from_str "1RB0LG_1LC0RG_0RA1RD_0RF1LE_1LD0LE_---0RB_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LG_0LA1LD_0LF1RE_1RD0RE_---0LB_1LC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5629_10 : ~halts (TM_from_str "1RB0LG_1LC1LG_0RD0LB_1RF0RE_1RF---_0RG1RD_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RG_0LD0RB_1LF0LE_1LF---_0LG1LD_1LA0RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5629_11 : ~halts (TM_from_str "1RB0LG_1LC1RE_---1LD_0LE1LA_1RF1RA_0LD0RB_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_---1RD_0RE1RA_1LF1LA_0RD0LB_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5629_12 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RE0LD_0LC0LB_0RA0RF_1RG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_0LE0RD_0RC0RB_0LA0LF_1LG---_0RG1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5629_13 : ~halts (TM_from_str "1RB0LG_1RC0LA_1LD1LF_0LE0LD_1RE0LF_0RF0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_1RD1RF_0RE0RD_1LE0RF_0LF0LA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5629_14 : ~halts (TM_from_str "1RB0LG_1RC0LF_1LD0RF_0RB0LE_1LA0RF_0LD0RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_1RD0LF_0LB0RE_1RA0LF_0RD0LD_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5629_15 : ~halts (TM_from_str "1RB0LG_1RC0RC_0RD1LC_1RE1LD_1LF1RA_---1LE_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_0LD1RC_1LE1RD_1RF1LA_---1RE_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5629_16 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD1LF_---1RE_1RF1LE_1LC1RA_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD1RF_---1LE_1LF1RE_1RC1LA_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5629_17 : ~halts (TM_from_str "1RB0LG_1RC1RA_0LD0RB_---1LE_1RB0LF_1RE1LD_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_0RD0LB_---1RE_1LB0RF_1LE1RD_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5629_18 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD1RG_0LE1LF_1RB1LD_---0RE_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1LD1LG_0RE1RF_1LB1RD_---0LE_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5629_19 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD1RB_1RG0LE_0RG1LF_0LA0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD1LB_1LG0RE_0LG1RF_0RA0RD_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5629_20 : ~halts (TM_from_str "1RB0RA_0LC0RF_0RB0LD_1LE1LC_1LC0LA_1RE1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LF_0LB0RD_1RE1RC_1RC0RA_1LE1LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5629_21 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LG0LD_1RE1LC_1LF1RA_---0LC_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LA_1RG0RD_1LE1RC_1RF1LA_---0RC_1RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5629_22 : ~halts (TM_from_str "1RB0RA_0RC1RB_0LD---_1RE1LA_1LF1RD_1LA0LG_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LB_0RD---_1LE1RA_1RF1LD_1RA0RG_0LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5629_23 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE0RC_0LF0LG_1LC0RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RA0RD_1RE0LC_0RF0RG_1RC0LB_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5629_24 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LF1LD_0RE---_1LB0LC_1RG0LG_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RF1RD_0LE---_1RB0RC_1LG0RG_0RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
