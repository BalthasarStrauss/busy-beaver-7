(* CTL7D_3932.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3932) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3932_00 : ~halts (TM_from_str "1RB1RE_1LC0RE_0RD0LD_1RA1RF_0RD0LF_1LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_0LD0RD_1LA1LF_0LD0RF_1RB1LG_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3932_01 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD0LC_1RA0RF_0RC1LG_---0LG_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1RD0RC_1LA0LF_0LC1RG_---0RG_0LD1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3932_02 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LE1LD_1LE---_1LF0LB_1RG0LE_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1RE1RD_1RE---_1RF0RB_1LG0RE_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3932_03 : ~halts (TM_from_str "1RB1RE_1LC0RG_1RD0LD_1LB0LA_0RF0LD_0RA1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LG_1LD0RD_1RB0RA_0LF0RD_0LA1RF_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3932_04 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RF_1LE1RG_1LF0LF_1RC0LE_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LF_1RE1LG_1RF0RF_1LC0RE_0LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3932_05 : ~halts (TM_from_str "1RB1RE_1RC0LA_1LD0RA_0LA1LB_1RF1RG_0RD0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RA_1RD0LA_0RA1RB_1LF1LG_0LD0RF_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3932_06 : ~halts (TM_from_str "1RB1RE_1RC0RG_1LD0LG_1RB1LE_1LD1LF_1LA0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LG_1RD0RG_1LB1RE_1RD1RF_1RA0RD_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3932_07 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LD0RG_1LB1LE_1RF0LB_---1RC_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_1RD0LG_1RB1RE_1LF0RB_---1LC_1LA1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3932_08 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD0LB_0RA0LC_1RF0LD_1LF0RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_1RD0RB_0LA0RC_1LF0RD_1RF0LD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3932_09 : ~halts (TM_from_str "1RB1RF_0LC---_1LE0RD_1LC1RA_1RA0LG_1LF0RD_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1RE0LD_1RC1LA_1LA0RG_1RF0LD_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3932_10 : ~halts (TM_from_str "1RB1RF_0LC0LB_1LD0RD_1RE0LD_1LA0RA_0RG1LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RB_1RD0LD_1LE0RD_1RA0LA_0LG1RB_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3932_11 : ~halts (TM_from_str "1RB1RF_0LC0LC_1LE1LD_1LB0RG_0RA0LB_1RG---_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RC_1RE1RD_1RB0LG_0LA0RB_1LG---_1LC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3932_12 : ~halts (TM_from_str "1RB1RF_0LC0LD_1RE1LD_1LB1LC_1LA1LB_1RG0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RD_1LE1RD_1RB1RC_1RA1RB_1LG0LA_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3932_13 : ~halts (TM_from_str "1RB1RF_0LC0RA_0LD1LD_1LE1LC_1LA0LD_1RG0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LA_0RD1RD_1RE1RC_1RA0RD_1LG0RG_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3932_14 : ~halts (TM_from_str "1RB1RF_0LC0RA_1LA0RD_1LE---_1LA1LG_1RC0LE_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LA_1RA0LD_1RE---_1RA1RG_1LC0RE_1LB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3932_15 : ~halts (TM_from_str "1RB1RF_0LC1RC_1RA1LD_0LE1LF_0LF---_1LB0LG_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LC_1LA1RD_0RE1RF_0RF---_1RB0RG_1RF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3932_16 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD---_1LE0LE_1RB0LD_0LD1LG_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD---_1RE0RE_1LB0RD_0RD1RG_0LE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3932_17 : ~halts (TM_from_str "1RB1RF_0RC0RE_1LD1LD_1LE0LC_1RA0LD_1RE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LE_1RD1RD_1RE0RC_1LA0RD_1LE1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3932_18 : ~halts (TM_from_str "1RB1RF_0RC0RG_0LD0LF_1LE1RA_1RF1LF_1RC0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LG_0RD0RF_1RE1LA_1LF1RF_1LC0RE_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3932_19 : ~halts (TM_from_str "1RB1RF_0RC1RB_0RD1LD_1LE1LA_0LF1LG_1LA1LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LB_0LD1RD_1RE1RA_0RF1RG_1RA1RC_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3932_20 : ~halts (TM_from_str "1RB1RF_0RC1RF_1RD0LG_1LD0LE_0LA1RG_1LG---_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LF_1LD0RG_1RD0RE_0RA1LG_1RG---_1LB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3932_21 : ~halts (TM_from_str "1RB1RF_1LC0LC_0LD1LC_1LE0LE_1RA0RC_0RG---_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_0RD1RC_1RE0RE_1LA0LC_0LG---_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3932_22 : ~halts (TM_from_str "1RB1RF_1LC0LC_1LD1RC_1RE0LB_0RE0RA_1RG0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1RD1LC_1LE0RB_0LE0LA_1LG0LA_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3932_23 : ~halts (TM_from_str "1RB1RF_1LC0LE_1LF1LD_1RE0LC_---1RA_1RG0RC_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_1RF1RD_1LE0RC_---1LA_1LG0LC_1RB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3932_24 : ~halts (TM_from_str "1RB1RF_1LC0RA_---1LD_0LE0LG_0RA0LB_1RG0RA_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_---1RD_0RE0RG_0LA0RB_1LG0LA_1LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
