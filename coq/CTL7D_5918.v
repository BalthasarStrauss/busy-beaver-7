(* CTL7D_5918.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5918) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5918_00 : ~halts (TM_from_str "1RB0RF_0RC0RD_0LD1RF_1LE0RG_1LA0LE_0RC1RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LD_0RD1LF_1RE0LG_1RA0RE_0LC1LC_1RD---") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5918_01 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD---_0LD1RA_1LE0RA_0RG1LF_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD---_0RD1LA_1RE0LA_0LG1RF_0LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5918_02 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD1RB_0LD1RC_1LE0RA_1RG0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD1LB_0RD1LC_1RE0LA_1LG0LB_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5918_03 : ~halts (TM_from_str "1RB0RF_0RC1LB_1RD0LB_0RE1RC_1LF1RA_0LG0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RB_1LD0RB_0LE1LC_1RF1LA_0RG0RC_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5918_04 : ~halts (TM_from_str "1RB0RF_0RC1LD_1LA---_0LD1LE_0LE1RA_0RF0RG_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RD_1RA---_0RD1RE_0RE1LA_0LF0LG_0RB0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5918_05 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RE1LD_1LB0LC_0RE1RA_0RG1RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1LE1RD_1RB0RC_0LE1LA_0LG1LE_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5918_06 : ~halts (TM_from_str "1RB0RF_1LC0LG_---0LD_0RE1LE_1RA0LB_1LB1RG_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_---0RD_0LE1RE_1LA0RB_1RB1LG_1LE1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5918_07 : ~halts (TM_from_str "1RB0RF_1LC0RA_0LE1LD_0LC0LG_0LF---_1LG1RF_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0RE1RD_0RC0RG_0RF---_1RG1LF_0LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5918_08 : ~halts (TM_from_str "1RB0RF_1LC0RA_0RA0LD_1LE0LF_1RB1LB_0LC1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_0LA0RD_1RE0RF_1LB1RB_0RC1RG_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5918_09 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LE1LD_1LB0LD_0RF---_0RG0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RA_0RE1RD_1RB0RD_0LF---_0LG0LG_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5918_10 : ~halts (TM_from_str "1RB0RF_1LC1LE_1LA1LD_1LB0LD_0LG0RA_0RD1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1RA1RD_1RB0RD_0RG0LA_0LD1LF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5918_11 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LE0LD_1LC0RC_1LF0LG_0RB0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RE0RD_1RC0LC_1RF0RG_0LB0RC_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5918_12 : ~halts (TM_from_str "1RB0RF_1LC1RA_0RB0LD_1LE1LG_1LF---_1LA0RA_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0LB0RD_1RE1RG_1RF---_1RA0LA_0RF0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5918_13 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_0LE1LG_1LF---_1LA0RA_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE0RD_0RE1RG_1RF---_1RA0LA_0RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5918_14 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_1LB1LG_1LF---_1LA0RA_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE0RD_1RB1RG_1RF---_1RA0LA_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5918_15 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LD1LC_0RE1LA_1RA0LD_---0LC_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1RD1RC_0LE1RA_1LA0RD_---0RC_1LE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5918_16 : ~halts (TM_from_str "1RB0RF_1RC---_0LD0LA_1LC1LE_1RG0LF_1RG1LB_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_0RD0RA_1RC1RE_1LG0RF_1LG1RB_1RD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5918_17 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD1RA_1LC1LE_---1LA_1RA0RG_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LB_1RD1LA_1RC1RE_---1RA_1LA0LG_0LF0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5918_18 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LD0RA_1LE0LC_0RA1LD_---1RG_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LD_1RD0LA_1RE0RC_0LA1RD_---1LG_1LG1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5918_19 : ~halts (TM_from_str "1RB0RG_0LC0LB_0RE0LD_1LB---_1LC0RF_1RE1RG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RB_0LE0RD_1RB---_1RC0LF_1LE1LG_0LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5918_20 : ~halts (TM_from_str "1RB0RG_0RC0RB_0RD0LF_1LE0RF_0LE1RA_0LG---_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LB_0LD0RF_1RE0LF_0RE1LA_0RG---_1RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5918_21 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD---_0LE1LE_0LD1RA_0LC1LE_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD---_0RE1RE_0RD1LA_0RC1RE_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5918_22 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LB1RC_0LB0LE_0LA1LF_0LG1LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_1RB1LC_0RB0RE_0RA1RF_0RG1RB_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5918_23 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LB1RC_0LE0LF_---0LA_0LA1LA_0RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_1RB1LC_0RE0RF_---0RA_0RA1RA_0LG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5918_24 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD0LF_0RE1LC_0RB1RC_0LD1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1RD0RF_0LE1RC_0LB1LC_0RD1RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
