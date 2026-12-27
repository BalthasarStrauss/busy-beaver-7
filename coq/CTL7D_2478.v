(* CTL7D_2478.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2478) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2478_00 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA0RD_1RF0LE_0RB0LA_---1RG_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA0LD_1LF0RE_0LB0RA_---1LG_0LB0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2478_01 : ~halts (TM_from_str "1RB1LD_1LC0RG_---1RA_1LC1LE_1LF0LA_1LA1RF_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_---1LA_1RC1RE_1RF0RA_1RA1LF_0RF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2478_02 : ~halts (TM_from_str "1RB1LD_1LC1LB_0RA0LC_1RE1LA_1RG1RF_0RD1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_0LA0RC_1LE1RA_1LG1LF_0LD1LF_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2478_03 : ~halts (TM_from_str "1RB1LD_1LC1LB_1RF0LD_1RE0LG_1RF---_1LG0RC_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_1LF0RD_1LE0RG_1LF---_1RG0LC_1LF1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2478_04 : ~halts (TM_from_str "1RB1LD_1LC1LC_1RE1LD_0LC1LA_0RF0RG_---1RE_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RC_1LE1RD_0RC1RA_0LF0LG_---1LE_1RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2478_05 : ~halts (TM_from_str "1RB1LD_1LC1LE_---1RD_1LA0LA_0RF1RE_0LA1RG_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RE_---1LD_1RA0RA_0LF1LE_0RA1LG_0LC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2478_06 : ~halts (TM_from_str "1RB1LD_1LC1RE_1RG0RA_1RE0LE_0RB1LF_---0RG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1LG0LA_1LE0RE_0LB1RF_---0LG_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2478_07 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RA0RA_0LE1LD_1RF0LF_0RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1LA0LA_0RE1RD_1LF0RF_0LB1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2478_08 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LB0RE_0LA0LG_0RF---_1RG0LA_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1RB0LE_0RA0RG_0LF---_1LG0RA_0LA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2478_09 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RG_0RB0LB_0LF---_1RG1LD_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA0LG_0LB0RB_0RF---_1LG1RD_0RG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2478_10 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LD0LC_1RG0LE_1LF1LF_0RC1RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RD0RC_1LG0RE_1RF1RF_0LC1LA_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2478_11 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LE_0LA0LB_1RF0RA_---1RG_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RE_0RA0RB_1LF0LA_---1LG_1RE1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2478_12 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1RE_1LA0LA_0RF1RB_---1RG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1LD1LE_1RA0RA_0LF1LB_---1LG_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2478_13 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LE_1LE1RD_1RA1LC_1RG0RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RE_1RE1LD_1LA1RC_1LG0LC_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2478_14 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1RE_0RF0LA_1LC0RD_0LE1LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1LE_0LF0RA_1RC0LD_0RE1RC_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2478_15 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD---_1LE1RD_1LG1LF_1LA1RG_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1LD---_1RE1LD_1RG1RF_1RA1LG_1LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2478_16 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RF_1RE0LB_---1RC_1LG0RD_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LF_1LE0RB_---1LC_1RG0LD_0RG1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2478_17 : ~halts (TM_from_str "1RB1LD_1RC1LF_1RD0RA_1LA1LE_0LD0RF_1RG1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RF_1LD0LA_1RA1RE_0RD0LF_1LG1LE_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2478_18 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LD0LF_1RF0LE_1LG0RA_1LC1RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_1RD0RF_1LF0RE_1RG0LA_1RC1LE_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2478_19 : ~halts (TM_from_str "1RB1LE_0LB1LC_0LD1LC_1RE0LG_0RF0RA_---1RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RB1RC_0RD1RC_1LE0RG_0LF0LA_---1LG_1LA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2478_20 : ~halts (TM_from_str "1RB1LE_0RC---_1LD1RG_1LE0RE_1RA0LF_0LE0RG_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1RD1LG_1RE0LE_1LA0RF_0RE0LG_1RD0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2478_21 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LA_1LA0RC_1LF0LG_1LG0LE_0RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0RA_1RA0LC_1RF0RG_1RG0RE_0LD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2478_22 : ~halts (TM_from_str "1RB1LE_0RC0RA_1LD---_1LE1LD_1RB0LF_1LE0LG_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LA_1RD---_1RE1RD_1LB0RF_1RE0RG_0RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2478_23 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0LA_1LE1RE_1LA1LC_0RG1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0RA_1RE1LE_1RA1RC_0LG1LB_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2478_24 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1RF_1LE1RB_1RD0LA_0LE0RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1LF_1RE1LB_1LD0RA_0RE0LE_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
