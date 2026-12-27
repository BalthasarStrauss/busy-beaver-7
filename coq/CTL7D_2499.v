(* CTL7D_2499.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2499) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2499_00 : ~halts (TM_from_str "1RB0RB_0LC1RF_1LD1LC_1RE0LA_---1RA_0LE0RG_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LF_1RD1RC_1LE0RA_---1LA_0RE0LG_1LE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2499_01 : ~halts (TM_from_str "1RB0RB_0RC1RF_1LD0RD_1LE1RD_1RA0LE_0LG1RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LF_1RD0LD_1RE1LD_1LA0RE_0RG1LA_---0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2499_02 : ~halts (TM_from_str "1RB0RB_1LA1LC_0LD0RD_1RE0LE_1RF1LG_1LB0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA1RC_0RD0LD_1LE0RE_1LF1RG_1RB0RC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2499_03 : ~halts (TM_from_str "1RB0RB_1LA1RC_1RD1LE_1LC0RF_0LB0LC_0RG1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA1LC_1LD1RE_1RC0LF_0RB0RC_0LG1LB_---0RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2499_04 : ~halts (TM_from_str "1RB0RB_1LB1RC_1RF1LD_---0LE_1RC0LC_1LG1LA_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RB1LC_1LF1RD_---0RE_1LC0RC_1RG1RA_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2499_05 : ~halts (TM_from_str "1RB0RB_1LC0LC_1RD0LB_0RB1RE_1RF0RB_0RA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RC_1LD0RB_0LB1LE_1LF0LB_0LA1LG_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2499_06 : ~halts (TM_from_str "1RB0RB_1LC0LC_1RD0LB_1RA0RE_1RC1RF_0RG---_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RC_1LD0RB_1LA0LE_1LC1LF_0LG---_1LD0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2499_07 : ~halts (TM_from_str "1RB0RB_1LC1LB_0RD0LC_1LE1RF_1LA0RB_---1RG_0RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RB_0LD0RC_1RE1LF_1RA0LB_---1LG_0LE0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2499_08 : ~halts (TM_from_str "1RB0RB_1LC1LB_1RE0LD_1LB0LG_1LF1RF_0RC0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RB_1LE0RD_1RB0RG_1RF1LF_0LC0RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2499_09 : ~halts (TM_from_str "1RB0RB_1LC1LD_1RC0LD_0LE1RF_1LA0LD_0RA1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RD_1LC0RD_0RE1LF_1RA0RD_0LA1LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2499_10 : ~halts (TM_from_str "1RB0RB_1LC1RB_1LD0LB_1RE0LG_---1RF_1LG0RD_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1RD0RB_1LE0RG_---1LF_1RG0LD_0LC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2499_11 : ~halts (TM_from_str "1RB0RB_1LC1RF_0LA0LD_1RE0LF_0RB---_0RB1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_0RA0RD_1LE0RF_0LB---_0LB1RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2499_12 : ~halts (TM_from_str "1RB0RB_1RC0LD_1LB0LF_1RF1RE_0RA---_0LG0RD_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RD_1RB0RF_1LF1LE_0LA---_0RG0LD_0LC1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2499_13 : ~halts (TM_from_str "1RB0RB_1RC0RD_0LD1RG_0LE1LD_1RF0LG_1RA---_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LD_0RD1LG_0RE1RD_1LF0RG_1LA---_1LF0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2499_14 : ~halts (TM_from_str "1RB0RB_1RC0RF_0LD---_0LE1LD_0RA1RG_1RA0RG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LF_0RD---_0RE1RD_0LA1LG_1LA0LG_1RG0RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2499_15 : ~halts (TM_from_str "1RB0RC_0LA0LB_1RD0LC_1RE1RG_1LF1RA_1LB0RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0RB_1LD0RC_1LE1LG_1RF1LA_1RB0LG_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2499_16 : ~halts (TM_from_str "1RB0RC_0LA0LB_1RD0LC_1RE1RG_1LF1RA_1LB1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0RB_1LD0RC_1LE1LG_1RF1LA_1RB1RF_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2499_17 : ~halts (TM_from_str "1RB0RC_0LC0RG_1LE0LD_1RE1RE_0RF0LC_1LC1RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LG_1RE0RD_1LE1LE_0LF0RC_1RC1LA_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2499_18 : ~halts (TM_from_str "1RB0RC_0LC0RG_1RD1LC_---1RE_1RA0LF_1LA1LF_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LG_1LD1RC_---1LE_1LA0RF_1RA1RF_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2499_19 : ~halts (TM_from_str "1RB0RC_0LC1RA_1RD0RB_1LE1LB_1RC1LF_1LD0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LA_1LD0LB_1RE1RB_1LC1RF_1RD0RG_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2499_20 : ~halts (TM_from_str "1RB0RC_0RC0LA_1RD1LC_1RE1LF_1LC1RB_---0LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RA_1LD1RC_1LE1RF_1RC1LB_---0RG_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2499_21 : ~halts (TM_from_str "1RB0RC_0RC1RD_1LA1LF_0RE0RB_0LC---_1LG1LC_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LD_1RA1RF_0LE0LB_0RC---_1RG1RC_1RC0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2499_22 : ~halts (TM_from_str "1RB0RC_1LA---_1RD1LD_0LE1LD_1RF0LF_0RG1LA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_1LD1RD_0RE1RD_1LF0RF_0LG1RA_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2499_23 : ~halts (TM_from_str "1RB0RC_1LC---_0RD1LD_1RA1RE_0RG1LF_0LA1LE_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_0LD1RD_1LA1LE_0LG1RF_0RA1RE_1LF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2499_24 : ~halts (TM_from_str "1RB0RC_1LC---_1LG1RD_0RC1LE_---0LF_1RC0LD_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1RG1LD_0LC1RE_---0RF_1LC0RD_0RA1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
