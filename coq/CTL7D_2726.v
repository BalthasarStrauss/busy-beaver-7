(* CTL7D_2726.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2726) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2726_00 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD1LC_1RE0LF_1LA1RE_0LC0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD1RC_1LE0RF_1RA1LE_0RC0RG_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2726_01 : ~halts (TM_from_str "1RB1RB_1LC0RD_1RA0RD_1RG1LE_0LF1LB_1LA1LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LD_1LA0LD_1LG1RE_0RF1RB_1RA1RD_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2726_02 : ~halts (TM_from_str "1RB1RB_1LC0RG_0RE0LD_1RC1LF_---1RA_1RF0LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LG_0LE0RD_1LC1RF_---1LA_1LF0RA_1RC0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2726_03 : ~halts (TM_from_str "1RB1RB_1RC0LE_0RD1LC_1RE1RF_1LF1RA_---1LG_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RE_0LD1RC_1LE1LF_1RF1LA_---1RG_1RD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2726_04 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD1LE_1LA0LC_1LC0RC_1RG0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LF_1RD1RE_1RA0RC_1RC0LC_1LG0LA_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2726_05 : ~halts (TM_from_str "1RB1RC_0LB0RC_1LD0RF_1RA0LE_0RC0LD_1RA1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RB0LC_1RD0LF_1LA0RE_0LC0RD_1LA1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2726_06 : ~halts (TM_from_str "1RB1RC_0LC---_1LG0RD_1LE0LG_1LF0LF_1RA0LE_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RG0LD_1RE0RG_1RF0RF_1LA0RE_0LF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2726_07 : ~halts (TM_from_str "1RB1RC_0RC0LE_1RD1LG_1RE0RA_1LB0LF_1LE0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RE_1LD1RG_1LE0LA_1RB0RF_1RE0LB_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2726_08 : ~halts (TM_from_str "1RB1RC_0RC1RA_1LD1RF_0LE1LE_0LF0LD_1RA0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LA_1RD1LF_0RE1RE_0RF0RD_1LA0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2726_09 : ~halts (TM_from_str "1RB1RC_1LA1LB_1LF1RD_0RE1RG_1RC---_1LG0LF_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RB_1RF1LD_0LE1LG_1LC---_1RG0RF_0LC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2726_10 : ~halts (TM_from_str "1RB1RC_1LA1RE_0LD1LC_0RA0LG_1RB0RF_1RA1RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LE_0RD1RC_0LA0RG_1LB0LF_1LA1LB_---0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2726_11 : ~halts (TM_from_str "1RB1RC_1LC0RD_1LG0LD_1RE0LE_1RF1LC_0LA0LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LD_1RG0RD_1LE0RE_1LF1RC_0RA0RB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2726_12 : ~halts (TM_from_str "1RB1RC_1LC0RE_0LC1LD_1LA1LF_1RB1LE_---0LG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_0RC1RD_1RA1RF_1LB1RE_---0RG_1RE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2726_13 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD1LC_0LE0LE_1LF0LG_1RB1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD1RC_0RE0RE_1RF0RG_1LB1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2726_14 : ~halts (TM_from_str "1RB1RC_1LC1LB_0LD0LB_1LE0RE_1RF0LG_1RA0RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RB_0RD0RB_1RE0LE_1LF0RG_1LA0LF_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2726_15 : ~halts (TM_from_str "1RB1RC_1LC1LF_0LF1RD_1RE1LD_---0RA_0LA1LG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RF_0RF1LD_1LE1RD_---0LA_0RA1RG_1LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2726_16 : ~halts (TM_from_str "1RB1RC_1LC1LG_1LG0LD_1RE0LE_0RF1LC_1LA1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RG_1RG0RD_1LE0RE_0LF1RC_1RA1LE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2726_17 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RB0LD_1RA0LC_0RF0RG_1RA1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1LB0RD_1LA0RC_0LF0LG_1LA1LB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2726_18 : ~halts (TM_from_str "1RB1RC_1RC0LB_1LD0RF_1RE0LE_1RB0LD_1RA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RB_1RD0LF_1LE0RE_1LB0RD_1LA1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2726_19 : ~halts (TM_from_str "1RB1RC_1RC0RA_1LD0RF_1LE0LE_1RB0LD_0RD0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LA_1RD0LF_1RE0RE_1LB0RD_0LD0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2726_20 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD1RA_0LE1LE_0LF0LD_1RA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LG_1RD1LA_0RE1RE_0RF0RD_1LA0RE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2726_21 : ~halts (TM_from_str "1RB1RD_0LB1RC_1RD---_1LE0RG_1RA0LF_0RD0LE_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB1LC_1LD---_1RE0LG_1LA0RF_0LD0RE_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2726_22 : ~halts (TM_from_str "1RB1RD_0LC0LA_1RA1LB_0RE1LD_1RA0RF_1LF1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0RA_1LA1RB_0LE1RD_1LA0LF_1RF1LG_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2726_23 : ~halts (TM_from_str "1RB1RD_0LC0RA_1RD1LC_1RG1LE_---0LF_1RD0LD_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_1LD1RC_1LG1RE_---0RF_1LD0RD_1RC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2726_24 : ~halts (TM_from_str "1RB1RD_0LC0RG_0RE1LD_1LE0LC_1RF1LB_---1RA_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LG_0LE1RD_1RE0RC_1LF1RB_---1LA_1LD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
