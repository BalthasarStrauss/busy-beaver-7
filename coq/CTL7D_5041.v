(* CTL7D_5041.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5041) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5041_00 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_0RF1RE_0RG1RB_---0RG_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_0LF1LE_0LG1LB_---0LG_1LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5041_01 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0RF_0LA1RE_0RG1RF_1LG1LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0LF_0RA1LE_0LG1LF_1RG1RD_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5041_02 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LA_1RB0RE_0LD1RF_0RG1RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0RA_1LB0LE_0RD1LF_0LG1LB_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5041_03 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LA_1RB0RG_0LG0RF_1RG1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0RA_1LB0LG_0RG0LF_1LG1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5041_04 : ~halts (TM_from_str "1RB1LC_1LA1RF_0LD0LG_1RE1LD_0RB1RE_1RA0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_0RD0RG_1LE1RD_0LB1LE_1LA0RA_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5041_05 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0LA_1RE0RB_1LA1RB_0RG1RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1RD0RA_1LE0LB_1RA1LB_0LG1LE_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5041_06 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0LA_1RE0RB_1LG1RB_0RG1RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1RD0RA_1LE0LB_1RG1LB_0LG1LE_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5041_07 : ~halts (TM_from_str "1RB1LC_1LA1RF_1LD0LG_1RE0LD_1RE0RB_1RA0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1RD0RG_1LE0RD_1LE0LB_1LA0RA_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5041_08 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD1LD_1LG0LE_1LE1LB_0RD0RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1LD1RD_1RG0RE_1RE1RB_0LD0LF_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5041_09 : ~halts (TM_from_str "1RB1LC_1LA1RG_0LD0LA_0RE1RB_1RF1RB_---1RD_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_0RD0RA_0LE1LB_1LF1LB_---1LD_1LB0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5041_10 : ~halts (TM_from_str "1RB1LC_1LB0LC_0LD1RE_1LA0LF_1RA0RA_1LG0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB0RC_0RD1LE_1RA0RF_1LA0LA_1RG0RA_---0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5041_11 : ~halts (TM_from_str "1RB1LC_1LB0LC_1RD0LA_0RE1RF_1LA1RD_0LG1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB0RC_1LD0RA_0LE1LF_1RA1LD_0RG1LG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5041_12 : ~halts (TM_from_str "1RB1LC_1LC0LC_1RD1LB_0LE0RE_0RF0RA_0LG---_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RC_1LD1RB_0RE0LE_0LF0LA_0RG---_0RG0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5041_13 : ~halts (TM_from_str "1RB1LC_1LC0LF_1RF1LD_0LE---_0RB0RG_1LB0RG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RF_1LF1RD_0RE---_0LB0LG_1RB0LG_1RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5041_14 : ~halts (TM_from_str "1RB1LC_1LC0LF_1RF1LD_1LE0LG_0RA1LB_1LB1RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RF_1LF1RD_1RE0RG_0LA1RB_1RB1LD_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5041_15 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LA1LA_0LB1RE_0LB1RF_0RG0RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RA1RA_0RB1LE_0RB1LF_0LG0LE_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5041_16 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LE1LA_0RF0LC_1LA0RB_---1RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RE1RA_0LF0RC_1RA0LB_---1LG_0LC1LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5041_17 : ~halts (TM_from_str "1RB1LC_1LC1LF_0RD0LD_1RE1RF_1RF---_1LB1RG_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RF_0LD0RD_1LE1LF_1LF---_1RB1LG_0LC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5041_18 : ~halts (TM_from_str "1RB1LC_1LC1RF_1LA1RD_0RE0LE_1RC0LC_1RA0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LF_1RA1LD_0LE0RE_1LC0RC_1LA0LG_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5041_19 : ~halts (TM_from_str "1RB1LC_1LC1RG_1LD0LD_0LE0LC_1RE0RF_1LG---_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LG_1RD0RD_0RE0RC_1LE0LF_1RG---_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5041_20 : ~halts (TM_from_str "1RB1LC_1RC---_0LD1LF_1RE1LA_1RF0LA_1RG1RE_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_0RD1RF_1LE1RA_1LF0RA_1LG1LE_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5041_21 : ~halts (TM_from_str "1RB1LC_1RC0LE_1RD0RB_1LE0RF_1LB0LB_1RA0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RE_1LD0LB_1RE0LF_1RB0RB_1LA0LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5041_22 : ~halts (TM_from_str "1RB1LC_1RC0RD_0LA1LA_0LB1RE_0LB1RF_0RG0RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LD_0RA1RA_0RB1LE_0RB1LF_0LG0LE_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5041_23 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LA0RF_0LE0LA_0RC1LB_1RG1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB1LC_1RA0LF_0RE0RA_0LC1RB_1LG1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5041_24 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LA0RF_0LE0LA_1RE1LB_1RG1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB1LC_1RA0LF_0RE0RA_1LE1RB_1LG1RF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
