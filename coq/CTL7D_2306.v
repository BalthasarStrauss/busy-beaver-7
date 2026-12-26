(* CTL7D_2306.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2306) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2306_00 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0LB_1LB0LE_1RF0LC_1RG1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD0RB_1RB0RE_1LF0RC_1LG1LA_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2306_01 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RD1LC_1RF0LE_0LC1LD_0RG1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1LD1RC_1LF0RE_0RC1RD_0LG1LA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2306_02 : ~halts (TM_from_str "1RB1RD_1LC0RF_0RA1LD_0RE1RE_0RC0LF_1LB0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0LA1RD_0LE1LE_0LC0RF_1RB0RG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2306_03 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RA0LB_0RA1RE_0RF1RF_0RG1RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LA0RB_0LA1LE_0LF1LF_0LG1LD_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2306_04 : ~halts (TM_from_str "1RB1RD_1LC1LF_---1RA_1LE1RG_0LA1LB_0LG0LE_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_---1LA_1RE1LG_0RA1RB_0RG0RE_0LD1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2306_05 : ~halts (TM_from_str "1RB1RD_1LC1RE_---0LD_0RE1LG_1LF1RA_1RA1LF_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_---0RD_0LE1RG_1RF1LA_1LA1RF_1RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2306_06 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RA1RA_1LE0RC_1RF0LF_1RG0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1LA1LA_1RE0LC_1LF0RF_1LG0RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2306_07 : ~halts (TM_from_str "1RB1RD_1RC---_1LD0LG_1RA0RE_1RD1LF_0LE0LC_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1RD0RG_1LA0LE_1LD1RF_0RE0RC_1RE1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2306_08 : ~halts (TM_from_str "1RB1RD_1RC0LE_0RD1RD_1LB1RC_---1LF_0LG1RB_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_0LD1LD_1RB1LC_---1RF_0RG1LB_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2306_09 : ~halts (TM_from_str "1RB1RD_1RC0LF_1LD1LC_1RG1RE_---0LF_0LB1LB_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_1RD1RC_1LG1LE_---0RF_0RB1RB_0LA1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2306_10 : ~halts (TM_from_str "1RB1RD_1RC0RA_0LA0LE_1LC1RF_1LG1RF_0RA---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LA_0RA0RE_1RC1LF_1RG1LF_0LA---_0LB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2306_11 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LA0RA_1RG1LE_1LC0LE_---0RA_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_1RA0LA_1LG1RE_1RC0RE_---0LA_0LE0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2306_12 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD1RB_1LE0LE_1RF0LD_0RA0RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD1LB_1RE0RE_1LF0RD_0LA0LD_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2306_13 : ~halts (TM_from_str "1RB1RD_1RC1LC_0LA0LC_1LE1RG_---0LF_1RG0LF_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RC_0RA0RC_1RE1LG_---0RF_1LG0RF_0LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2306_14 : ~halts (TM_from_str "1RB1RD_1RC1RA_1LD0LG_0RB0LE_1LE0LF_1LD1LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LA_1RD0RG_0LB0RE_1RE0RF_1RD1RC_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2306_15 : ~halts (TM_from_str "1RB1RE_0RC0LE_0RD0LG_1LE0RA_0LF1RC_1LC0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RE_0LD0RG_1RE0LA_0RF1LC_1RC0RE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2306_16 : ~halts (TM_from_str "1RB1RE_0RC0RA_0LD0LF_1LA0LF_0RF0LE_1LD1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LA_0RD0RF_1RA0RF_0LF0RE_1RD1LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2306_17 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LD---_1LA1RA_1LF0LE_1RG0LG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LD_1RD---_1RA1LA_1RF0RE_1LG0RG_1LA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2306_18 : ~halts (TM_from_str "1RB1RE_0RC0RG_1RD1RB_1LA---_1LA1LF_0LE1LE_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1LD1LB_1RA---_1RA1RF_0RE1RE_1LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2306_19 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LA0RC_1LB1LE_1RF0LB_---0RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RD_1RA0LC_1RB1RE_1LF0RB_---0LG_1LA1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2306_20 : ~halts (TM_from_str "1RB1RE_1LB0LC_1RD0RG_0LA1RA_1LF---_1LG0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB0RC_1LD0LG_0RA1LA_1RF---_1RG0RG_1LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2306_21 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD0LG_0RA0LF_1RC0RE_1LC---_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1RC_1RD0RG_0LA0RF_1LC0LE_1RC---_1LD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2306_22 : ~halts (TM_from_str "1RB1RE_1LC---_0LD0LC_1RD0RE_1LF1RA_1LG0LD_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_0RD0RC_1LD0LE_1RF1LA_1RG0RD_0RC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2306_23 : ~halts (TM_from_str "1RB1RE_1LC0LA_0RA0LD_1LB0LD_1LF1RF_0RC0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0LA0RD_1RB0RD_1RF1LF_0LC0LG_---1LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2306_24 : ~halts (TM_from_str "1RB1RE_1LC0LE_0RA0LD_1LB1LF_0RD1RF_0RC0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RE_0LA0RD_1RB1RF_0LD1LF_0LC0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
