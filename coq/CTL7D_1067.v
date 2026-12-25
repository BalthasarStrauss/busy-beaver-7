(* CTL7D_1067.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1067) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1067_00 : ~halts (TM_from_str "1RB1LE_0LC1RC_1RE0LD_0LE0LC_0RF0RG_1LB1RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LC_1LE0RD_0RE0RC_0LF0LG_1RB1LC_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1067_01 : ~halts (TM_from_str "1RB1LE_0LC1RC_1RG0RD_1RE0RD_1RF0LA_1LA0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LC_1LG0LD_1LE0LD_1LF0RA_1RA0RF_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1067_02 : ~halts (TM_from_str "1RB1LE_0LC1RC_1RG0RD_1RE0RE_1RF0LA_1LA0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LC_1LG0LD_1LE0LE_1LF0RA_1RA0RF_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1067_03 : ~halts (TM_from_str "1RB1LE_0LC1RC_1RG0RD_1RE1LF_1RF0LA_1LA0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LC_1LG0LD_1LE1RF_1LF0RA_1RA0RF_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1067_04 : ~halts (TM_from_str "1RB1LE_0LC1RC_1RG0RD_1RE1RA_1RF0LA_1LA0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LC_1LG0LD_1LE1LA_1LF0RA_1RA0RF_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1067_05 : ~halts (TM_from_str "1RB1LE_0LC1RC_1RG0RD_1RE1RB_1RF0LA_1LA0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LC_1LG0LD_1LE1LB_1LF0RA_1RA0RF_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1067_06 : ~halts (TM_from_str "1RB1LE_0LC1RD_---1LA_1RB1RD_1RG0LF_1LE1LG_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LD_---1RA_1LB1LD_1LG0RF_1RE1RG_0RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1067_07 : ~halts (TM_from_str "1RB1LE_0LC1RD_0RB1LA_1RB0RF_1LD1LF_1LC0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LD_0LB1RA_1LB0LF_1RD1RF_1RC0RG_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1067_08 : ~halts (TM_from_str "1RB1LE_0LC1RD_0RD1LC_1LB1RA_0LA1RF_---0RG_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LD_0LD1RC_1RB1LA_0RA1LF_---0LG_1RE0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1067_09 : ~halts (TM_from_str "1RB1LE_0LC1RE_1RD1RC_1LE0RC_0LA0LF_0LG1LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LE_1LD1LC_1RE0LC_0RA0RF_0RG1RD_---1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1067_10 : ~halts (TM_from_str "1RB1LE_0LC1RF_---1RD_1LA1LD_0LD1LG_0RB1RB_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LF_---1LD_1RA1RD_0RD1RG_0LB1LB_0RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1067_11 : ~halts (TM_from_str "1RB1LE_0LC1RF_0RD1RD_1LA0RA_0LF---_1LG0LG_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LF_0LD1LD_1RA0LA_0RF---_1RG0RG_0RD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1067_12 : ~halts (TM_from_str "1RB1LE_0LC1RF_1LD1LC_1RE1LE_0RB0LD_1RG0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LF_1RD1RC_1LE1RE_0LB0RD_1LG0RC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1067_13 : ~halts (TM_from_str "1RB1LE_0LC1RF_1RD1LB_1LA---_0RB0LE_1RG0RA_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LF_1LD1RB_1RA---_0LB0RE_1LG0LA_1LD0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1067_14 : ~halts (TM_from_str "1RB1LE_0LC1RF_1RD1LC_0RB1LE_0LG0LF_1RA0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LF_1LD1RC_0LB1RE_0RG0RF_1LA0RD_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1067_15 : ~halts (TM_from_str "1RB1LE_0LC1RF_1RD1RC_0LA1RA_---1LF_1LD0LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LF_1LD1LC_0RA1LA_---1RF_1RD0RG_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1067_16 : ~halts (TM_from_str "1RB1LE_0LC1RF_1RE0RD_1RE1RC_1LA0LA_1RG0RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LF_1LE0LD_1LE1LC_1RA0RA_1LG0LE_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1067_17 : ~halts (TM_from_str "1RB1LE_0LC1RF_1RG1RD_1LA1RG_1LA0LA_---0RD_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LF_1LG1LD_1RA1LG_1RA0RA_---0LD_1LB0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1067_18 : ~halts (TM_from_str "1RB1LE_0LC1RG_---0LD_1RA1LD_1LC0LF_1LA1LA_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LG_---0RD_1LA1RD_1RC0RF_1RA1RA_0LC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1067_19 : ~halts (TM_from_str "1RB1LE_0LC1RG_---0LD_1RA1LD_1LC0LF_1RD1LA_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LG_---0RD_1LA1RD_1RC0RF_1LD1RA_0LC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1067_20 : ~halts (TM_from_str "1RB1LE_0LC1RG_0LD1LC_1RE0LC_0RF1LE_1RA0RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LG_0RD1RC_1LE0RC_0LF1RE_1LA0LD_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1067_21 : ~halts (TM_from_str "1RB1LE_0LC1RG_0RE1LD_1RA0LA_1RF0LB_0RG---_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LG_0LE1RD_1LA0RA_1LF0RB_0LG---_0RE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1067_22 : ~halts (TM_from_str "1RB1LE_0LC1RG_0RG1RD_1RE0RD_1LA0LF_1LE1LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LG_0LG1LD_1LE0LD_1RA0RF_1RE1RC_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1067_23 : ~halts (TM_from_str "1RB1LE_0RC---_0LD0RD_1LE1RD_0RG0LF_1LC0LA_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_0RD0LD_1RE1LD_0LG0RF_1RC0RA_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1067_24 : ~halts (TM_from_str "1RB1LE_0RC---_0RD0LG_1LE0RF_1LF1LE_1RC1RA_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_0LD0RG_1RE0LF_1RF1RE_1LC1LA_0RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
