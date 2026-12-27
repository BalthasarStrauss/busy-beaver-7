(* CTL7D_3412.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3412) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3412_00 : ~halts (TM_from_str "1RB1LF_0RC0RD_1LA0LB_1LE1RG_0LA---_0LE0LC_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LD_1RA0RB_1RE1LG_0RA---_0RE0RC_0LC1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3412_01 : ~halts (TM_from_str "1RB1LF_0RC0RE_1RD0RF_1LE0RD_0LF1LB_0LA1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LE_1LD0LF_1RE0LD_0RF1RB_0RA1RG_1RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3412_02 : ~halts (TM_from_str "1RB1LF_0RC1LF_1LD0LB_1RE1LD_1LB0RD_1LG0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RF_1RD0RB_1LE1RD_1RB0LD_1RG0RC_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3412_03 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD0RB_0RE---_1LA1LE_0LE0LG_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1RD0LB_0LE---_1RA1RE_0RE0RG_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3412_04 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD0LE_1LC0RF_0LA---_0LG0LD_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD0RE_1RC0LF_0RA---_0RG0RD_0LA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3412_05 : ~halts (TM_from_str "1RB1LF_0RC1RC_1RD0LE_1LE1LB_0LG0RA_1LD---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LC_1LD0RE_1RE1RB_0RG0LA_1RD---_0RA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3412_06 : ~halts (TM_from_str "1RB1LF_0RC1RE_1RD---_1RE1RA_1LA0RG_1RD0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_1LD---_1LE1LA_1RA0LG_1LD0RG_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3412_07 : ~halts (TM_from_str "1RB1LF_0RC1RE_1RD0LA_0LB1RE_1RF---_1RG0LC_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_1LD0RA_0RB1LE_1LF---_1LG0RC_1RC0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3412_08 : ~halts (TM_from_str "1RB1LF_0RC1RE_1RD1RB_0LB---_1LA0LC_0LA0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_1LD1LB_0RB---_1RA0RC_0RA0RG_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3412_09 : ~halts (TM_from_str "1RB1LF_1LC---_1RE0LD_1LC1RG_0RF0RC_1LG0LC_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_1LE0RD_1RC1LG_0LF0LC_1RG0RC_1RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3412_10 : ~halts (TM_from_str "1RB1LF_1LC0LA_0LA1RD_1RE1LD_1LA0RD_1LG0LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_0RA1LD_1LE1RD_1RA0LD_1RG0RB_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3412_11 : ~halts (TM_from_str "1RB1LF_1LC0LC_1LE0RD_1RA1LB_1LD1RF_---0LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RC_1RE0LD_1LA1RB_1RD1LF_---0RG_1LA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3412_12 : ~halts (TM_from_str "1RB1LF_1LC0RD_---0RD_1RA0LE_1LD0LG_1RB0LD_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_---0LD_1LA0RE_1RD0RG_1LB0RD_1RF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3412_13 : ~halts (TM_from_str "1RB1LF_1LC0RD_0LA1LA_---1RE_0RC0RA_1RD0LG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0RA1RA_---1LE_0LC0LA_1LD0RG_1LB0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3412_14 : ~halts (TM_from_str "1RB1LF_1LC0RF_1RD0LC_1RE---_0RG1RF_1RB1LG_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_1LD0RC_1LE---_0LG1LF_1LB1RG_0RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3412_15 : ~halts (TM_from_str "1RB1LF_1LC1LA_---1RD_1RE1LD_1LB0RD_1LC0LG_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RA_---1LD_1LE1RD_1RB0LD_1RC0RG_1RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3412_16 : ~halts (TM_from_str "1RB1LF_1LC1LD_0RD0LB_0RG1RE_0RA0RF_1LB1RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RD_0LD0RB_0LG1LE_0LA0LF_1RB1LD_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3412_17 : ~halts (TM_from_str "1RB1LF_1LC1LF_1RD0LD_1LB1LE_1LD1RA_0LG1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RF_1LD0RD_1RB1RE_1RD1LA_0RG1LG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3412_18 : ~halts (TM_from_str "1RB1LF_1LC1LG_1RD0LB_---1RE_1RA0RF_0RD0RC_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RG_1LD0RB_---1LE_1LA0LF_0LD0LC_1LE1RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3412_19 : ~halts (TM_from_str "1RB1LF_1LC1RB_0RG1LD_0LE0LA_1RF0LE_0RB0LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_0LG1RD_0RE0RA_1LF0RE_0LB0RC_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3412_20 : ~halts (TM_from_str "1RB1LF_1LC1RG_0LD0LC_1RD1LE_1LC1RF_1RA0RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_0RD0RC_1LD1RE_1RC1LF_1LA0LE_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3412_21 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0RF_0RE1LG_1LF1RE_1LC0LD_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0LF_0LE1RG_1RF1LE_1RC0RD_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3412_22 : ~halts (TM_from_str "1RB1LF_1RC0LB_1RD0RD_1LE0RF_---1RA_1RG1LA_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_1LD0LD_1RE0LF_---1LA_1LG1RA_1LA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3412_23 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD0LF_---0LE_1RF0RF_1LG1LA_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD0RF_---0RE_1LF0LF_1RG1RA_1RA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3412_24 : ~halts (TM_from_str "1RB1LF_1RC1LB_0RD1RC_0LE1RE_1LA1RE_---1LG_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RB_0LD1LC_0RE1LE_1RA1LE_---1RG_0RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
