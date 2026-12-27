(* CTL7D_2392.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2392) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2392_00 : ~halts (TM_from_str "1RB1RB_1RC---_0LD0RD_1RF0LE_1LD1LE_0RA0RG_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC---_0RD0LD_1LF0RE_1RD1RE_0LA0LG_1LC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2392_01 : ~halts (TM_from_str "1RB1RB_1RC0RF_1LD1LE_1LA1LC_0LC1LC_0RG1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LF_1RD1RE_1RA1RC_0RC1RC_0LG1LA_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2392_02 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD0LB_0LE0LD_1RE1LC_0RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LF_1RD0RB_0RE0RD_1LE1RC_0LA1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2392_03 : ~halts (TM_from_str "1RB1RC_0LC0RC_1RD1LC_1RG1LE_---0LF_0RB0LD_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LC_1LD1RC_1LG1RE_---0RF_0LB0RD_1RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2392_04 : ~halts (TM_from_str "1RB1RC_0LC0RD_1LD0LD_1RE0LC_1RF0RD_1LC1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LD_1RD0RD_1LE0RC_1LF0LD_1RC1LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2392_05 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RE1LD_0LB0LG_1RF---_0RA1RF_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RB_1LE1RD_0RB0RG_1LF---_0LA1LF_0LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2392_06 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LE_1LE0LD_1RF0RD_0RA0RG_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_0LD0RE_1RE0RD_1LF0LD_0LA0LG_1RG0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2392_07 : ~halts (TM_from_str "1RB1RC_0RC1RG_1LD1RD_1RA0LE_1RD0LF_1RD1LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LG_1RD1LD_1LA0RE_1LD0RF_1LD1RE_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2392_08 : ~halts (TM_from_str "1RB1RC_1LA0RA_1RA1RD_1LE1RE_1RF0LC_1LG---_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LA_1LA1LD_1RE1LE_1LF0RC_1RG---_1RE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2392_09 : ~halts (TM_from_str "1RB1RC_1LA0RC_0LB1RD_1LE1RB_---1LF_1LB0LG_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LC_0RB1LD_1RE1LB_---1RF_1RB0RG_1RF1RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2392_10 : ~halts (TM_from_str "1RB1RC_1LA1RE_0LD1LC_1RA1LF_0RG1LF_0LA0RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LE_0RD1RC_1LA1RF_0LG1RF_0RA0LC_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2392_11 : ~halts (TM_from_str "1RB1RC_1LC---_1LD0RA_1RF1LE_1LF0LC_0LA0LG_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1RD0LA_1LF1RE_1RF0RC_0RA0RG_0RE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2392_12 : ~halts (TM_from_str "1RB1RC_1LC0RC_0RG0LD_0LE0LF_1RA1LA_1LD0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LC_0LG0RD_0RE0RF_1LA1RA_1RD0RD_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2392_13 : ~halts (TM_from_str "1RB1RC_1LC1RE_1LA1LD_1LC0LC_1RB0RF_1RG1RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1RA1RD_1RC0RC_1LB0LF_1LG1LB_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2392_14 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RB0LD_1RC0LC_1RF0RG_0LE0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1LB0RD_1LC0RC_1LF0LG_0RE0LB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2392_15 : ~halts (TM_from_str "1RB1RC_1RC0LG_1LD1RA_1LB0LE_0LA1LF_0LA1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RG_1RD1LA_1RB0RE_0RA1RF_0RA1RD_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2392_16 : ~halts (TM_from_str "1RB1RC_1RC0RG_0LD1RE_1LF0LC_0RF---_0RG0LB_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_0RD1LE_1RF0RC_0LF---_0LG0RB_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2392_17 : ~halts (TM_from_str "1RB1RC_1RC1LF_1LD0RA_---0LE_0LF0LF_1LB1LG_1LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RF_1RD0LA_---0RE_0RF0RF_1RB1RG_1RD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2392_18 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RA_1RE1LF_1RF1LE_0RG0LG_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1RD1LA_1LE1RF_1LF1RE_0LG0RG_1RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2392_19 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RC_1LE0RG_1LF0LD_1RC1LE_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1RD1LC_1RE0LG_1RF0RD_1LC1RE_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2392_20 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RA0LC_0LB0RE_1RF1RE_1RG0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_0LA0RC_0RB0LE_1LF1LE_1LG0RA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2392_21 : ~halts (TM_from_str "1RB1RD_1LC1LB_1LD0LC_0RE1RG_0RF1RE_1RA1LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1RD0RC_0LE1LG_0LF1LE_1LA1RC_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2392_22 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RA0LB_0RA1RE_0RF1RF_0RG1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LA0RB_0LA1LE_0LF1LF_0LG1LD_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2392_23 : ~halts (TM_from_str "1RB1RD_1LC1RB_---0RA_1LE1RF_0LA1LE_1RC0LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_---0LA_1RE1LF_0RA1RE_1LC0RG_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2392_24 : ~halts (TM_from_str "1RB1RD_1LC1RD_0LF0LD_1RE0RB_1RA1RG_1RD0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LD_0RF0RD_1LE0LB_1LA1LG_1LD0RC_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
