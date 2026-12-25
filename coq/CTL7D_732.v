(* CTL7D_732.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 732) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_732_00 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LD0RB_0LE1LD_1LA1RE_1LB0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_1RD0LB_0RE1RD_1RA1LE_1RB0RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_732_01 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD1RG_0LE0LD_1RE0RB_1RE1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD1LG_0RE0RD_1LE0LB_1LE1RA_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_732_02 : ~halts (TM_from_str "1RB0LF_1RC1RE_0LD---_1LE1RD_1LF0RB_0LG1LE_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_0RD---_1RE1LD_1RF0LB_0RG1RE_0RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_732_03 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD1LC_1LE1RF_1LF0LE_0LB0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1LD1RC_1RE1LF_1RF0RE_0RB0LA_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_732_04 : ~halts (TM_from_str "1RB0LG_0LC---_1RD1LC_1LC1LE_1LD1RF_0RE1LA_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1LD1RC_1RC1RE_1RD1LF_0LE1RA_1LF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_732_05 : ~halts (TM_from_str "1RB0LG_0LC0RA_---1LD_1RE1LA_1LF0RD_1LB0LA_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_---1RD_1LE1RA_1RF0LD_1RB0RA_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_732_06 : ~halts (TM_from_str "1RB0LG_0RC0LA_1LD0LA_1RE---_0RA1RF_1LC0RD_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RA_1RD0RA_1LE---_0LA1LF_1RC0LD_1LD1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_732_07 : ~halts (TM_from_str "1RB0LG_0RC0LB_1LD1RC_1LE0RB_1RF1LA_---0RC_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RB_1RD1LC_1RE0LB_1LF1RA_---0LC_1RF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_732_08 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RA_1LE0RD_0LE1LF_1LG---_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0LA_1RE0LD_0RE1RF_1RG---_1RA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_732_09 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD0RC_0LE0LB_1LG1LF_0LD---_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD0LC_0RE0RB_1RG1RF_0RD---_1RA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_732_10 : ~halts (TM_from_str "1RB0LG_0RC0RD_0RD0RA_1LE1RC_1LF0RA_1LA0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_0LD0LA_1RE1LC_1RF0LA_1RA0RE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_732_11 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD0LC_1RB0RA_1RF1LB_1LA1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1RD0RC_1LB0LA_1LF1RB_1RA1LA_1RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_732_12 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD1RF_1RB1RB_1LF1RD_0LG---_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1RD1LF_1LB1LB_1RF1LD_0RG---_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_732_13 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD1RF_1RB1RB_1LF1RD_0LG---_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1RD1LF_1LB1LB_1RF1LD_0RG---_1LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_732_14 : ~halts (TM_from_str "1RB0LG_0RC1LE_1RD0LA_1LD1RE_1LF0RD_---1LG_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RE_1LD0RA_1RD1LE_1RF0LD_---1RG_0RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_732_15 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD0RB_1LE---_1RF1LD_0LA1LB_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD0LB_1RE---_1LF1RD_0RA1RB_0LD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_732_16 : ~halts (TM_from_str "1RB0LG_0RC1RD_1LD1RB_1RE---_1RF0LB_1LG0RA_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LD_1RD1LB_1LE---_1LF0RB_1RG0LA_1LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_732_17 : ~halts (TM_from_str "1RB0LG_0RC1RE_0LD---_1LB0RF_1LD0RF_1LG1RB_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LE_0RD---_1RB0LF_1RD0LF_1RG1LB_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_732_18 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RA_0RE0LF_1LE1LA_0RD0LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD1LA_0LE0RF_1RE1RA_0LD0RC_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_732_19 : ~halts (TM_from_str "1RB0LG_1LC---_1LD0LD_1RE0RF_1RC1LA_1RE1LC_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1RD0RD_1LE0LF_1LC1RA_1LE1RC_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_732_20 : ~halts (TM_from_str "1RB0LG_1LC---_1RD0LC_0RE0LF_1RF0LC_1RA1RF_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1LD0RC_0LE0RF_1LF0RC_1LA1LF_1RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_732_21 : ~halts (TM_from_str "1RB0LG_1LC0LD_0LF0RD_1RA1RE_0RB1RB_---1LG_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_0RF0LD_1LA1LE_0LB1LB_---1RG_0RA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_732_22 : ~halts (TM_from_str "1RB0LG_1LC0LD_1LA1LB_1RF0RE_1RD1RB_1LC0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_1RA1RB_1LF0LE_1LD1LB_1RC0RG_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_732_23 : ~halts (TM_from_str "1RB0LG_1LC0LE_0LF1LD_1LE1LC_1LF0RF_1RA0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_0RF1RD_1RE1RC_1RF0LF_1LA0RA_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_732_24 : ~halts (TM_from_str "1RB0LG_1LC0LF_1LD0LD_1RE0RG_0RB1LA_0RG---_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_1RD0RD_1LE0LG_0LB1RA_0LG---_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
