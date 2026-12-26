(* CTL7D_2347.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2347) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2347_00 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RE0LD_1LA1LF_0RA0RC_0RE0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1LE0RD_1RA1RF_0LA0LC_0LE0RG_1LC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2347_01 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LD1LB_0LE0LG_0RF1LB_1RB1RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1RD1RB_0RE0RG_0LF1RB_1LB1LA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2347_02 : ~halts (TM_from_str "1RB0LB_1LC1LF_1RE1LD_1LB0LE_1LA0RF_0RG1RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RF_1LE1RD_1RB0RE_1RA0LF_0LG1LE_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2347_03 : ~halts (TM_from_str "1RB0LB_1RC0RC_0LD0RG_1LA1LE_1LD0RF_---1RE_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LC_0RD0LG_1RA1RE_1RD0LF_---1LE_0RG1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2347_04 : ~halts (TM_from_str "1RB0LB_1RC0RC_1LD1RE_1LA1RE_0RC1LF_---0LG_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LC_1RD1LE_1RA1LE_0LC1RF_---0RG_0LD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2347_05 : ~halts (TM_from_str "1RB0LB_1RC1LA_1LD0LE_1RE0LA_1RC0RF_1RD0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_1RD0RE_1LE0RA_1LC0LF_1LD0LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2347_06 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RG_0RF0LE_1RB0LD_0LG---_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD0LG_0LF0RE_1LB0RD_0RG---_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2347_07 : ~halts (TM_from_str "1RB0LB_1RC1RF_1LD0RA_0RA0LE_0LD1LD_0RG---_1LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LF_1RD0LA_0LA0RE_0RD1RD_0LG---_1RB1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2347_08 : ~halts (TM_from_str "1RB0LC_0LC0RF_0RA0LD_1LE---_1LB0RG_1RC1LD_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LF_0LA0RD_1RE---_1RB0LG_1LC1RD_0LC1LE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2347_09 : ~halts (TM_from_str "1RB0LC_0RC---_1LD0RF_1LE1LE_0LA0LB_0LA0RG_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1RD0LF_1RE1RE_0RA0RB_0RA0LG_1RF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2347_10 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RF_0LE0LC_0LA1LB_0RG0RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD1LF_0RE0RC_0RA1RB_0LG0LB_---0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2347_11 : ~halts (TM_from_str "1RB0LC_0RC0RG_1LD0RD_1LE1LA_1LA0LF_0LC---_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LG_1RD0LD_1RE1RA_1RA0RF_0RC---_1RB0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2347_12 : ~halts (TM_from_str "1RB0LC_0RC1LD_1LA1LC_0LD1RE_0RG1RF_1LA1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RD_1RA1RC_0RD1LE_0LG1LF_1RA1LD_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2347_13 : ~halts (TM_from_str "1RB0LC_0RC1RG_0RD1LD_1LE1LF_1LC0LE_1LA---_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LG_0LD1RD_1RE1RF_1RC0RE_1RA---_0LD0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2347_14 : ~halts (TM_from_str "1RB0LC_1LA---_0RD0LE_1LE1RE_1RF1LA_1LG0RD_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_0LD0RE_1RE1LE_1LF1RA_1RG0LD_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2347_15 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LD_1RE1LA_1LG0LF_---0RG_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RD_1LE1RA_1RG0RF_---0LG_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2347_16 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0RG_0RE1LF_1LC0RF_0LC1LF_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0LG_0LE1RF_1RC0LF_0RC1RF_0RE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2347_17 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LA1RG_1LD1LE_1LF---_0RC0LF_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_1RA1LG_1RD1RE_1RF---_0LC0RF_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2347_18 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LB_1RA0LF_1RB1RE_0LG1LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD1RB_1LA0RF_1LB1LE_0RG1RB_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2347_19 : ~halts (TM_from_str "1RB0LC_1LA1LD_0LB---_1RF0LE_0LD0RC_0RD0RG_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_0RB---_1LF0RE_0RD0LC_0LD0LG_0LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2347_20 : ~halts (TM_from_str "1RB0LC_1LA1LE_0RD0LA_1LB---_1RC1RF_0RG0RE_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RE_0LD0RA_1RB---_1LC1LF_0LG0LE_1RA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2347_21 : ~halts (TM_from_str "1RB0LC_1LA1LF_1LD0RE_1LE0LB_1RC1RA_---1LG_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RF_1RD0LE_1RE0RB_1LC1LA_---1RG_1RD1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2347_22 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LG_1RE1RF_1RB1RF_0RA---_1LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA0RG_1LE1LF_1LB1LF_0LA---_1RC1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2347_23 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB0LE_1LC1RA_0LD0RF_0RG---_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RB0RE_1RC1LA_0RD0LF_0LG---_0RC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2347_24 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA0LA_0RE1RG_1RF1RB_0LF1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1LA0RA_0LE1LG_1LF1LB_0RF1LA_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
