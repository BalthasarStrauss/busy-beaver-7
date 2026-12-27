(* CTL7D_2456.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2456) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2456_00 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RD0LC_1LA0RB_0RG1LF_0LB0LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1LD0RC_1RA0LB_0LG1RF_0RB0RF_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2456_01 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LE1LD_0RE1LF_1RD0LC_1LG1LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0RE1RD_0LE1RF_1LD0RC_1RG1RA_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2456_02 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LD1LB_0RA0LC_1RF0RD_---0RC_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1RD1RB_0LA0RC_1LF0LD_---0LC_1LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2456_03 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RA0LD_1LC0LF_1RF---_0LD0RA_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1LA0RD_1RC0RF_1LF---_0RD0LA_0LC0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2456_04 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LB1LD_1RE0LB_1RF---_0LA1RG_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RD_1RB1RD_1LE0RB_1LF---_0RA1LG_0LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2456_05 : ~halts (TM_from_str "1RB1RE_1RC0LD_1RD0RF_1LB0LE_1RG1LD_1RC1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RD_1LD0LF_1RB0RE_1LG1RD_1LC1LA_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2456_06 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD0RC_1LA0LD_1LG0LF_---1LC_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD0LC_1RA0RD_1RG0RF_---1RC_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2456_07 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD1LC_1RB1LE_1LG0LF_1LC1LD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD1RC_1LB1RE_1RG0RF_1RC1RD_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2456_08 : ~halts (TM_from_str "1RB1RE_1RC1LA_1RD0RF_1LD0RA_1LB0LE_0RC1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RA_1LD0LF_1RD0LA_1RB0RE_0LC1LG_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2456_09 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LD0RG_1LB1LE_0RF0LB_---1LB_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_1RD0LG_1RB1RE_0LF0RB_---1RB_1LA1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2456_10 : ~halts (TM_from_str "1RB1RF_0LC0RF_---1LD_1LE1LD_0LF0LB_1LG0LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LF_---1RD_1RE1RD_0RF0RB_1RG0RD_0LA1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2456_11 : ~halts (TM_from_str "1RB1RF_0LC1LE_0RE1LD_0RE0LB_1LD1RA_0RG---_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RE_0LE1RD_0LE0RB_1RD1LA_0LG---_1LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2456_12 : ~halts (TM_from_str "1RB1RF_0RC0LA_1LD1LD_1LE0LC_1RA0LD_0RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RA_1RD1RD_1RE0RC_1LA0RD_0LE1LG_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2456_13 : ~halts (TM_from_str "1RB1RF_0RC0LE_0RD1LC_1LE0LA_1LF0LG_1LB1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RE_0LD1RC_1RE0RA_1RF0RG_1RB1RC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2456_14 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD0RG_1LE1LA_1RD0LB_0RD0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD0LG_1RE1RA_1LD0RB_0LD0LA_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2456_15 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0LD_1RE0LC_0RA1RC_1RG---_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD0RD_1LE0RC_0LA1LC_1LG---_1RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2456_16 : ~halts (TM_from_str "1RB1RF_1LC---_0LA0LD_1LE0RC_1RF1LG_1RA0RE_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0RA0RD_1RE0LC_1LF1RG_1LA0LE_0RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2456_17 : ~halts (TM_from_str "1RB1RF_1LC---_0RE1LD_0LE1LF_1RC0LD_1RG1RG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0LE1RD_0RE1RF_1LC0RD_1LG1LG_1RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2456_18 : ~halts (TM_from_str "1RB1RF_1LC0LA_1LE0LD_1LC1LC_1RA0LC_0RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_1RE0RD_1RC1RC_1LA0RC_0LE1LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2456_19 : ~halts (TM_from_str "1RB1RF_1LC0LB_---0LD_1RE1LG_0RA1LE_0RG1RF_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_---0RD_1LE1RG_0LA1RE_0LG1LF_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2456_20 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RG1LD_1RE1LF_---0RD_1RA1LB_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1LG1RD_1LE1RF_---0LD_1LA1RB_1LC0LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2456_21 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LD0LB_1LA0RC_1LF1LA_0RA0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1RD0RB_1RA0LC_1RF1RA_0LA0LG_0LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2456_22 : ~halts (TM_from_str "1RB1RF_1LC0RG_---0LD_1RE0LE_0RF0LB_1LG1RE_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_---0RD_1LE0RE_0LF0RB_1RG1LE_0RA0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2456_23 : ~halts (TM_from_str "1RB1RF_1LC1LB_1LD0LB_0RE0LA_1RG0RA_1LA0RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1RD0RB_0LE0RA_1LG0LA_1RA0LE_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2456_24 : ~halts (TM_from_str "1RB1RF_1LC1LE_---0LD_1RA0LF_1LG0RA_1RE1LC_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_---0RD_1LA0RF_1RG0LA_1LE1RC_0RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
