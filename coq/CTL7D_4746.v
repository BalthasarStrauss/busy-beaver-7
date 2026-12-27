(* CTL7D_4746.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4746) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4746_00 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD0LA_1LA1RF_0LA1LE_1RG1RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD0RA_1RA1LF_0RA1RE_1LG1LC_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4746_01 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_0LA1LE_0LF1LG_---1RD_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_0RA1RE_0RF1RG_---1LD_0RD0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4746_02 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD---_0RE0RD_1LF1RE_1RF0LA_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LG_1LD---_0LE0LD_1RF1LE_1LF0RA_1LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4746_03 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LD1LB_0RE0LG_1LF0RA_1LB1RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RF_1RD1RB_0LE0RG_1RF0LA_1RB1LD_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4746_04 : ~halts (TM_from_str "1RB1LA_1RC0LE_0RD1RG_0LE---_1RF1LE_0LA0RG_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_0LD1LG_0RE---_1LF1RE_0RA0LG_1LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4746_05 : ~halts (TM_from_str "1RB1LA_1RC0RA_0LD0RG_1LE1LD_1LF0LE_0RA0LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_0RD0LG_1RE1RD_1RF0RE_0LA0RD_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4746_06 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RB_1LE1LD_0RB1LF_0LA0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LB_1RE1RD_0LB1RF_0RA0RG_---0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4746_07 : ~halts (TM_from_str "1RB1LA_1RC1LC_0RD1RG_0LE---_1RF1LE_0LA0RG_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RC_0LD1LG_0RE---_1LF1RE_0RA0LG_1LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4746_08 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD0RG_0RE1LD_1LA1RB_1RE0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_0LD0LG_0LE1RD_1RA1LB_1LE0RD_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4746_09 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LG1LD_1RB0RA_1RA0LF_0RB1LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_0RG1RD_1LB0LA_1LA0RF_0LB1RF_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4746_10 : ~halts (TM_from_str "1RB1LB_1LC1RG_0RG1LD_1LE0LC_1RF0RD_---1RE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LG_0LG1RD_1RE0RC_1LF0LD_---1LE_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4746_11 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1LF_1LA0LD_1LA1RE_0LG0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD1RF_1RA0RD_1RA1LE_0RG0RA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4746_12 : ~halts (TM_from_str "1RB1LC_0RC1RB_0LD0LF_1RE0LG_1LF1RE_0RE1LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LB_0RD0RF_1LE0RG_1RF1LE_0LE1RA_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4746_13 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LD0LA_1RE0LF_1RB1RB_0RB0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_0RD0RA_1LE0RF_1LB1LB_0LB0RG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4746_14 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_0RF0RE_0RA1RB_1LE0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_0LF0LE_0LA1LB_1RE0LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4746_15 : ~halts (TM_from_str "1RB1LC_1LC---_0LE0LD_1LC1LF_1RF0RF_0RG0LG_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_0RE0RD_1RC1RF_1LF0LF_0LG0RG_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4746_16 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1LF_0LE0LC_1RF0RF_0RG0LG_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1RD1RF_0RE0RC_1LF0LF_0LG0RG_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4746_17 : ~halts (TM_from_str "1RB1LD_1LB0RC_1LA1RC_1LC1LE_0LF0LA_---0LG_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB0LC_1RA1LC_1RC1RE_0RF0RA_---0RG_1RA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4746_18 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_0LE0LA_0LC0LG_0RF1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_0RE0RA_0RC0RG_0LF1LB_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4746_19 : ~halts (TM_from_str "1RB1LD_1RC---_1LD0LC_1RE1LA_0RE0RF_1LG0LD_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RD0RC_1LE1RA_0LE0LF_1RG0RD_0RG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4746_20 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LA0LF_0RA0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA1LC_1RE0RA_1RA0RF_0LA0RG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4746_21 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA---_0LA0LE_1LF1LA_1LA0RD_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA---_0RA0RE_1RF1RA_1RA0LD_1RE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4746_22 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LA0RB_0LG0LE_1LF1LE_0RA0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1RA0LB_0RG0RE_1RF1RE_0LA0RF_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4746_23 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA0RA_0LC0LF_0LG0LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA0LA_0RC0RF_0RG0RA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4746_24 : ~halts (TM_from_str "1RB1LE_1LC---_1RD1RC_1LA0LF_1RC0LD_1RG1LF_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_1LD1LC_1RA0RF_1LC0RD_1LG1RF_1RA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
