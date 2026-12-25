(* CTL7D_621.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 621) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_621_00 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_0RF1RG_1LG1RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1LA0RC_0LF1LG_1RG1LC_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_621_01 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_0RF1RG_1RD1RC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1LA0RC_0LF1LG_1LD1LC_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_621_02 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_1RF---_0RG1RC_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1LA0RC_1LF---_0LG1LC_1RC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_621_03 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_1RF0RG_0RG0LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1LA0RC_1LF0LG_0LG0RA_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_621_04 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_1RF0RG_1RD1LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1LA0RC_1LF0LG_1LD1RA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_621_05 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_1RF1RB_1RG0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1LA0RC_1LF1LB_1LG0RA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_621_06 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD1LC_1RA0LD_1RF0RG_0RC---_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD1RC_1LA0RD_1LF0LG_0LC---_0RF1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_621_07 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD1LD_1LA1RG_1RF0LF_1LC0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD1RD_1RA1LG_1LF0RF_1RC0LA_---0RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_621_08 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD1RA_0RB0LF_1LB0RB_0LG---_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD1LA_0LB0RF_1RB0LB_0RG---_1LG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_621_09 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD1RA_1RE1LD_0RB1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD1LA_1LE1RD_0LB1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_621_10 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LF1RA_1RE0LE_0RB1LG_0LD0RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RF1LA_1LE0RE_0LB1RG_0RD0LD_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_621_11 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LD0LB_0RE0LB_0RF0RG_0RB1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_0RD0RB_0LE0RB_0LF0LG_0LB1LA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_621_12 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LD0LB_0RE0LB_0RF0RG_0RB1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_0RD0RB_0LE0RB_0LF0LG_0LB1LA_0LC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_621_13 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LD0LC_1LE1RA_1RA0LG_0RA---_0LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_0RD0RC_1RE1LA_1LA0RG_0LA---_0RE1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_621_14 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LD1LB_1RE1LC_0RA1LA_0LG0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_0RD1RB_1LE1RC_0LA1RA_0RG0LG_---0RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_621_15 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LD1LB_1RE1LC_0RA1LA_1LG0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_0RD1RB_1LE1RC_0LA1RA_1RG0LG_---0RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_621_16 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LD1LB_1RE1LC_0RA1LE_1LG0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_0RD1RB_1LE1RC_0LA1RE_1RG0LG_---0RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_621_17 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LB0RA_1LE1LD_1LA0LD_---1RG_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_1RB0LA_1RE1RD_1RA0RD_---1LG_0LB0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_621_18 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LE0LD_0RB0LB_1LA0LG_0RB1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_1RE0RD_0LB0RB_1RA0RG_0LB1LB_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_621_19 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LE0RA_0RB1RD_1RD0LE_0RG1RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_1RE0LA_0LB1LD_1LD0RE_0LG1LC_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_621_20 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LE0RA_1LC0LD_1LA0LB_1LC0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_1RE0LA_1RC0RD_1RA0RB_1RC0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_621_21 : ~halts (TM_from_str "1RB0RD_1LC1RF_1LE0RA_1LC0LF_1LA0LB_1LC0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_1RE0LA_1RC0RF_1RA0RB_1RC0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_621_22 : ~halts (TM_from_str "1RB0RD_1LC1RG_---0LD_1RE0LE_1RF1LC_1LB0LA_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_---0RD_1LE0RE_1LF1RC_1RB0RA_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_621_23 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD1LC_1RE1LF_1RA0RC_1RA0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_0RD1RC_1LE1RF_1LA0LC_1LA0RF_1RF---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_621_24 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LE0LD_1LE0LB_0RF0LE_0LD1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_0RE0RD_1RE0RB_0LF0RE_0RD1LA_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
