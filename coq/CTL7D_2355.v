(* CTL7D_2355.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2355) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2355_00 : ~halts (TM_from_str "1RB0LG_1RC0RE_0LD1LC_1LA1LD_0RB0LF_1RE---_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_0RD1RC_1RA1RD_0LB0RF_1LE---_0RE0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2355_01 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD0RB_1LE1LC_1LA0RF_0RC1RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD0LB_1RE1RC_1RA0LF_0LC1LE_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2355_02 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD1LD_1LA1LC_1RA1RF_---0RA_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD1RD_1RA1RC_1LA1LF_---0LA_0LE1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2355_03 : ~halts (TM_from_str "1RB0LG_1RC1LC_0RD0LC_0RE0RA_1LF1RD_1LA0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RC_0LD0RC_0LE0LA_1RF1LD_1RA0RF_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2355_04 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RC_0LF1LE_1LB0LA_0RB0LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LC_0RF1RE_1RB0RA_0LB0RD_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2355_05 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD1LC_1RA1LE_---0LF_1RB0RA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD1RC_1LA1RE_---0RF_1LB0LA_1RA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2355_06 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RE1LD_1LB1LF_1LC1RA_1LG---_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LE1RD_1RB1RF_1RC1LA_1RG---_1RF0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2355_07 : ~halts (TM_from_str "1RB0RA_0LC0LD_1RD1LC_1RG0RE_0LF---_1LF1LB_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RD_1LD1RC_1LG0LE_0RF---_1RF1RB_1LA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2355_08 : ~halts (TM_from_str "1RB0RA_0LC0RE_0RG0RD_1LA---_1LF1RC_0LG0LF_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LE_0LG0LD_1RA---_1RF1LC_0RG0RF_1LA0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2355_09 : ~halts (TM_from_str "1RB0RA_0LC0RG_0LD1LD_1RE0LA_1LC0RF_1RD---_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LG_0RD1RD_1LE0RA_1RC0LF_1LD---_0RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2355_10 : ~halts (TM_from_str "1RB0RA_1LC0LE_0RD0LD_1LB1RA_---1LF_1LG0LC_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RE_0LD0RD_1RB1LA_---1RF_1RG0RC_1RF1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2355_11 : ~halts (TM_from_str "1RB0RA_1LC0RC_1RA1LD_0RE0LF_0LE0LB_1LG---_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LC_1LA1RD_0LE0RF_0RE0RB_1RG---_1RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2355_12 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD0LC_1LA0LG_0RF0RA_0LB---_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_1RD0RC_1RA0RG_0LF0LA_0RB---_1RC1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2355_13 : ~halts (TM_from_str "1RB0RA_1LC1RG_1RE0LD_1LC0LC_1RF0RC_1RG---_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1LE0RD_1RC0RC_1LF0LC_1LG---_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2355_14 : ~halts (TM_from_str "1RB0RA_1RC0LG_0LD0RE_0RF1LC_---0LC_1RA1LG_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RG_0RD0LE_0LF1RC_---0RC_1LA1RG_1LF1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2355_15 : ~halts (TM_from_str "1RB0RA_1RC1LB_1LD0RE_1LB0LC_0RF1RG_---1LC_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RB_1RD0LE_1RB0RC_0LF1LG_---1RC_0LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2355_16 : ~halts (TM_from_str "1RB0RB_0LC0LE_1RF0RD_1LE1RC_1LB1LB_0RD1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RE_1LF0LD_1RE1LC_1RB1RB_0LD1LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2355_17 : ~halts (TM_from_str "1RB0RB_0RC0LC_1LD1RF_1RE1LA_0LD1LE_1RA1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RC_1RD1LF_1LE1RA_0RD1RE_1LA1LG_---1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2355_18 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LD_0RE1LG_1LF0LB_1LA0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1LD0RD_0LE1RG_1RF0RB_1RA0RC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2355_19 : ~halts (TM_from_str "1RB0RB_1LC0LB_1RD0LB_0LF1RE_1RD0RF_0RC0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RB_1LD0RB_0RF1LE_1LD0LF_0LC0LG_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2355_20 : ~halts (TM_from_str "1RB0RB_1LC0LD_1LD1RC_0RE1LB_1RA0RF_---1RG_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_1RD1LC_0LE1RB_1LA0LF_---1LG_1RC1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2355_21 : ~halts (TM_from_str "1RB0RB_1LC0LD_1RE1LD_0LC0RB_0RA0RF_0RG0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_1LE1RD_0RC0LB_0LA0LF_0LG0LB_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2355_22 : ~halts (TM_from_str "1RB0RB_1LC0LF_0LC0LD_1RE0LF_0RA0RG_1RD0LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RF_0RC0RD_1LE0RF_0LA0LG_1LD0RD_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2355_23 : ~halts (TM_from_str "1RB0RB_1LC0LG_0LA0LD_1RE0LE_0RF1LA_1LC1RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RG_0RA0RD_1LE0RE_0LF1RA_1RC1LE_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2355_24 : ~halts (TM_from_str "1RB0RB_1LC0RG_0LA1RD_0RB1LE_---0LF_1RD0LD_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_0RA1LD_0LB1RE_---0RF_1LD0RD_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
