(* CTL7D_3369.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3369) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3369_00 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA1LB_1LG0RA_0RE0RF_1LF0LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA1RB_1RG0LA_0LE0LF_1RF0RB_---1RD") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3369_01 : ~halts (TM_from_str "1RB1LE_1LC1RG_1LD0LC_1RE0LA_---0RF_1LD1LG_0RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_1RD0RC_1LE0RA_---0LF_1RD1RG_0LB0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3369_02 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD1RF_0LB0RG_1LB0LA_1RA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RE_1LD1LF_0RB0LG_1RB0RA_1LA1LG_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3369_03 : ~halts (TM_from_str "1RB1LE_1RC0LG_1RD0LC_0RE0RF_1LE1LC_---1RA_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_1LD0RC_0LE0LF_1RE1RC_---1LA_1RA0RG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3369_04 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD0LF_0RB1RA_0RG1LC_1RE1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD0RF_0LB1LA_0LG1RC_1LE1RF_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3369_05 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0LE_1RF0RA_0LC0LC_0RC0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD0RE_1LF0LA_0RC0RC_0LC0LD_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3369_06 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LD0RG_---0LA_0LF0LD_1RG1LA_1LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RD_1RD0LG_---0RA_0RF0RD_1LG1RA_1RG1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3369_07 : ~halts (TM_from_str "1RB1LE_1RC1LF_1RD1RD_1LA0RB_0LA0LC_0RG1RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RF_1LD1LD_1RA0LB_0RA0RC_0LG1LD_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3369_08 : ~halts (TM_from_str "1RB1LE_1RC1RA_1LD0LE_1RF0RA_0LC0RG_0RC0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LA_1RD0RE_1LF0LA_0RC0LG_0LC0LD_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3369_09 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD0LE_1RE0RF_0LF0LA_0RA1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LA_1LD0RE_1LE0LF_0RF0RA_0LA1LG_1RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3369_10 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD0RF_1LE0LA_1RB1RG_0RD1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD0LF_1RE0RA_1LB1LG_0LD1LE_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3369_11 : ~halts (TM_from_str "1RB1LF_0LB1RC_1RD---_1LE0LF_1RG1RA_0LD0LD_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RB1LC_1LD---_1RE0RF_1LG1LA_0RD0RD_0LD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3369_12 : ~halts (TM_from_str "1RB1LF_0LC1LC_---0RD_0RE1RD_1LF0LG_1LA0LE_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RC_---0LD_0LE1LD_1RF0RG_1RA0RE_0RC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3369_13 : ~halts (TM_from_str "1RB1LF_0LC1RD_1LA1LC_1RG1RE_1LC0RA_0LE0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LD_1RA1RC_1LG1LE_1RC0LA_0RE0RA_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3369_14 : ~halts (TM_from_str "1RB1LF_0RC---_0LD1RD_1RE0RG_1LA0RA_0RC0LG_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC---_0RD1LD_1LE0LG_1RA0LA_0LC0RG_1RF0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3369_15 : ~halts (TM_from_str "1RB1LF_0RC1LF_0RD0RB_1LD1LE_0LA1RB_0RF0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RF_0LD0LB_1RD1RE_0RA1LB_0LF0RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3369_16 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA1LG_0RE0RB_0LC---_1LC0LF_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA1RG_0LE0LB_0RC---_1RC0RF_1RF1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3369_17 : ~halts (TM_from_str "1RB1LF_0RC1RE_0RD1RB_0LE---_1RF0RC_1LA1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_0LD1LB_0RE---_1LF0LC_1RA1RG_0RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3369_18 : ~halts (TM_from_str "1RB1LF_0RC1RE_1RD---_1LE0RG_0RG1RA_0LG1LD_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_1LD---_1RE0LG_0LG1LA_0RG1RD_1LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3369_19 : ~halts (TM_from_str "1RB1LF_1LC0LB_1RE1RD_0LE1LB_0LA0RC_1LG---_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RB_1LE1LD_0RE1RB_0RA0LC_1RG---_0LD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3369_20 : ~halts (TM_from_str "1RB1LF_1LC0LB_1RE1RD_0LE1LB_0LA0RC_1LG---_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RB_1LE1LD_0RE1RB_0RA0LC_1RG---_0LD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3369_21 : ~halts (TM_from_str "1RB1LF_1LC1LD_1RD0LB_1RG0RE_1RA1LD_1LB1RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RD_1LD0RB_1LG0LE_1LA1RD_1RB1LD_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3369_22 : ~halts (TM_from_str "1RB1LF_1LC1RA_---1RD_1LA0RE_1RD1LE_1LB0LG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_---1LD_1RA0LE_1LD1RE_1RB0RG_1RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3369_23 : ~halts (TM_from_str "1RB1LF_1LC1RA_1RD1LC_---1RE_1RG1RB_0RC0LA_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_1LD1RC_---1LE_1LG1LB_0LC0RA_1RA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3369_24 : ~halts (TM_from_str "1RB1LF_1LC1RA_1RG1LD_1RE0RF_1LB1LA_0RG0LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_1LG1RD_1LE0LF_1RB1RA_0LG0RE_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
