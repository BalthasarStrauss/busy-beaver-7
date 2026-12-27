(* CTL7D_3892.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3892) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3892_00 : ~halts (TM_from_str "1RB1RE_1LC0RG_0RA0LD_1LB0LD_1RB1RF_0RC---_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_0LA0RD_1RB0RD_1LB1LF_0LC---_1LD0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3892_01 : ~halts (TM_from_str "1RB1RE_1LC0RG_1LD0LB_0RA0LC_0RF1RD_1LC0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1RD0RB_0LA0RC_0LF1LD_1RC0LD_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3892_02 : ~halts (TM_from_str "1RB1RE_1LC1LB_1RD0LB_0RG1RE_0LE1RF_0RA1RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1LD0RB_0LG1LE_0RE1LF_0LA1LD_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3892_03 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD1LC_1RE1LA_0RB0RF_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD1RC_1LE1RA_0LB0LF_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3892_04 : ~halts (TM_from_str "1RB1RE_1LC1RE_0RA0LD_1RA1LF_1RB1RG_0LE0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LE_0LA0RD_1LA1RF_1LB1LG_0RE0RC_0LC---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3892_05 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RB0LD_1RE0LC_1RB---_0RG0LB_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LB0RD_1LE0RC_1LB---_0LG0RB_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3892_06 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LE1LD_1RA1LC_1RF0LC_1RA0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1RE1RD_1LA1RC_1LF0RC_1LA0LA_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3892_07 : ~halts (TM_from_str "1RB1RE_1RC---_1LD0RA_0LF1LE_1RG0LD_1LE1LF_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD0LA_0RF1RE_1LG0RD_1RE1RF_0LG0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3892_08 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0LG_0LA0RF_1LF1LD_1RA1LC_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1LD0RG_0RA0LF_1RF1RD_1LA1RC_0RA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3892_09 : ~halts (TM_from_str "1RB1RE_1RC---_1RD1LD_1LE1RG_1LF0LF_1RC0LE_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1LD1RD_1RE1LG_1RF0RF_1LC0RE_0LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3892_10 : ~halts (TM_from_str "1RB1RE_1RC0LD_1LD0RF_1LE1LB_1RA0LC_0RE1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RD_1RD0LF_1RE1RB_1LA0RC_0LE1LG_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3892_11 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD1RG_1RB1LD_1LG1LF_---0LE_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD1LG_1LB1RD_1RG1RF_---0RE_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3892_12 : ~halts (TM_from_str "1RB1RE_1RC0RC_0LD0RA_1LD1LC_1LF1RG_0LA0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LC_0RD0LA_1RD1RC_1RF1LG_0RA0RE_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3892_13 : ~halts (TM_from_str "1RB1RE_1RC1LA_1RD0RF_1LD0RA_1LB0LE_0RC0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RA_1LD0LF_1RD0LA_1RB0RE_0LC0LG_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3892_14 : ~halts (TM_from_str "1RB1RF_0LC---_1LE0RD_1LC1RA_1RA0LG_1LF0RD_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1RE0LD_1RC1LA_1LA0RG_1RF0LD_1RE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3892_15 : ~halts (TM_from_str "1RB1RF_0LC0LD_---1RD_0LE1LD_1LF1LE_0RG1LB_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RD_---1LD_0RE1RD_1RF1RE_0LG1RB_0LA1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3892_16 : ~halts (TM_from_str "1RB1RF_0LC0LF_0RA1LD_1RC0LE_0RF0LG_1LB1RC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RF_0LA1RD_1LC0RE_0LF0RG_1RB1LC_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3892_17 : ~halts (TM_from_str "1RB1RF_0LC0RA_0LD1LD_1LE0RG_1LA0LA_0LB0RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LA_0RD1RD_1RE0LG_1RA0RA_0RB0LE_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3892_18 : ~halts (TM_from_str "1RB1RF_0LC0RD_1LA1LC_1RC0LE_0RC0LD_---1RG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LD_1RA1RC_1LC0RE_0LC0RD_---1LG_1LA1RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3892_19 : ~halts (TM_from_str "1RB1RF_0LC1LE_0RF1LD_0RE0LB_1LD1RA_0RG---_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RE_0LF1RD_0LE0RB_1RD1LA_0LG---_1LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3892_20 : ~halts (TM_from_str "1RB1RF_0RC---_0RD1LF_1RE1RA_1LC1RF_1LE0LG_1RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_0LD1RF_1LE1LA_1RC1LF_1RE0RG_1LG0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3892_21 : ~halts (TM_from_str "1RB1RF_0RC0LE_0RD0LA_1LE0LA_1LF0LC_1LB1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RE_0LD0RA_1RE0RA_1RF0RC_1RB1RG_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3892_22 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD0RG_1LE1LA_1RD0LB_0RD0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD0LG_1RE1RA_1LD0RB_0LD0LA_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3892_23 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0RC_0LE1RG_0LC1LF_1LA0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD0LC_0RE1LG_0RC1RF_1RA0RD_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3892_24 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0RF_1LE0LE_1RB0LD_1LG0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD0LF_1RE0RE_1LB0RD_1RG0RA_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
