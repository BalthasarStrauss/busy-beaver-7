(* CTL7D_5742.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5742) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5742_00 : ~halts (TM_from_str "1RB0RB_1LC1RA_1RB0LD_1RE1LF_0RD1LG_1LG0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1LB0RD_1LE1RF_0LD1RG_1RG0RC_---1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5742_01 : ~halts (TM_from_str "1RB0RB_1RC0LD_1LB0RF_0RB1LE_1RA0LG_1LF0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RD_1RB0LF_0LB1RE_1LA0RG_1RF0RE_---1RD") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5742_02 : ~halts (TM_from_str "1RB0RB_1RC0LG_1LD1RD_1RA1LE_---0LF_0RG1LF_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RG_1RD1LD_1LA1RE_---0RF_0LG1RF_0LC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5742_03 : ~halts (TM_from_str "1RB0RB_1RC1RA_1LD0LE_0RA0LD_0LG1LF_0LD1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LA_1RD0RE_0LA0RD_0RG1RF_0RD1RC_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5742_04 : ~halts (TM_from_str "1RB0RC_0LC0RA_1LD1RC_0RA1LE_0LF1LG_0LC---_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LA_1RD1LC_0LA1RE_0RF1RG_0RC---_0RE0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5742_05 : ~halts (TM_from_str "1RB0RC_0LC1RE_0LD1LC_0RA0LF_1RA1LD_0LG1LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LE_0RD1RC_0LA0RF_1LA1RD_0RG1RE_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5742_06 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA0LB_0LE0RG_0LG1LF_0LB1RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LA0RB_0RE0LG_0RG1RF_0RB1LB_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5742_07 : ~halts (TM_from_str "1RB0RC_1LC0RA_1LD0LD_0RE0LG_0LC0RF_1RB0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1RD0RD_0LE0RG_0RC0LF_1LB0RE_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5742_08 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RA1LD_0LE0LG_1RF0LB_1RC1RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_0LA1RD_0RE0RG_1LF0RB_1LC1LE_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5742_09 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RD1LC_0RA0RE_---1LA_1RA0LG_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LD1RC_0LA0LE_---1RA_1LA0RG_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5742_10 : ~halts (TM_from_str "1RB0RC_1LC1RG_1LD1RD_1LF0RE_0RD0LD_0LB1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1RD1LD_1RF0LE_0LD0RD_0RB1RA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5742_11 : ~halts (TM_from_str "1RB0RC_1RC---_1LD0RF_1LG1LE_0LE1RA_0RB0RA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD0LF_1RG1RE_0RE1LA_0LB0LA_1RC1LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5742_12 : ~halts (TM_from_str "1RB0RC_1RC0LG_1LD1RG_1LF1LE_---0LC_1RB1LC_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RG_1RD1LG_1RF1RE_---0RC_1LB1RC_0RE0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5742_13 : ~halts (TM_from_str "1RB0RC_1RC0RB_1LD0LE_0LD0RA_0RG0LF_1LG1LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LB_1RD0RE_0RD0LA_0LG0RF_1RG1RA_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5742_14 : ~halts (TM_from_str "1RB0RD_0LC0LA_0LD0LC_0RE1LB_0RF1RE_1RG---_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RA_0RD0RC_0LE1RB_0LF1LE_1LG---_1RA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5742_15 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_1LE1RF_1LD0RF_0RB0RG_0RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_1RE1LF_1RD0LF_0LB0LG_0LE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5742_16 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RB0LD_0LE0LF_0RF1LD_0RG---_0LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1LB0RD_0RE0RF_0LF1RD_0LG---_0RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5742_17 : ~halts (TM_from_str "1RB0RD_1LC1LA_0LC1RA_0RE0RG_1RF---_1LF1LB_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RA_0RC1LA_0LE0LG_1LF---_1RF1RB_1RG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5742_18 : ~halts (TM_from_str "1RB0RD_1LC1RA_0LB0LD_1RE1LF_1LF0RA_---0LG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_0RB0RD_1LE1RF_1RF0LA_---0RG_0LA0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5742_19 : ~halts (TM_from_str "1RB0RD_1LC1RF_0RE0LD_0LC0LB_1LA0RF_0RA0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_0LE0RD_0RC0RB_1RA0LF_0LA0RG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5742_20 : ~halts (TM_from_str "1RB0RD_1LC1RF_0RE0LD_0LC0LB_1LA0RF_0RA0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_0LE0RD_0RC0RB_1RA0LF_0LA0LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5742_21 : ~halts (TM_from_str "1RB0RD_1RC0LE_1LA1RB_0LB0RC_0LF1LD_1LB0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RE_1RA1LB_0RB0LC_0RF1RD_1RB0RG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5742_22 : ~halts (TM_from_str "1RB0RD_1RC0RG_1RD---_1LE0LD_1LA0LF_0RA0RD_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1LD---_1RE0RD_1RA0RF_0LA0LD_1LF0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5742_23 : ~halts (TM_from_str "1RB0RE_0LC0RF_0RA1LD_1LC0LF_1RA0LD_1RB1LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_0LA1RD_1RC0RF_1LA0RD_1LB1RG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5742_24 : ~halts (TM_from_str "1RB0RE_0LC1RC_1RG0RD_0LE1LA_0RF1LD_1LE1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LC_1LG0LD_0RE1RA_0LF1RD_1RE1LF_---1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
