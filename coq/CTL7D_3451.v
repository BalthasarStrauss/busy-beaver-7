(* CTL7D_3451.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3451) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3451_00 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RG_0LE1LF_1RA0LD_0RA0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LG_0RE1RF_1LA0RD_0LA0LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3451_01 : ~halts (TM_from_str "1RB1LE_0RC1LA_1RD1LC_1LB0RC_1LG0LF_1LC0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RA_1LD1RC_1RB0LC_1RG0RF_1RC0RA_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3451_02 : ~halts (TM_from_str "1RB1LE_0RC1LF_1LB1RD_1RE0RD_1LB0LF_1RG1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_1RB1LD_1LE0LD_1RB0RF_1LG1RA_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3451_03 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LG_1LE0RF_---1LA_0LB1LC_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RG_1RE0LF_---1RA_0RB1RC_1RA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3451_04 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RA_0LA---_0LF0LC_1LG0LC_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LA_0RA---_0RF0RC_1RG0RC_0LC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3451_05 : ~halts (TM_from_str "1RB1LE_0RC1RD_1LD1RB_1LA0RC_0LA1LF_0LG0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LD_1RD1LB_1RA0LC_0RA1RF_0RG0LA_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3451_06 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LD1LA_1RA0LD_1RD1RC_---0RG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1RD1RA_1LA0RD_1LD1LC_---0LG_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3451_07 : ~halts (TM_from_str "1RB1LE_0RC1RF_1RD---_1LA1LA_1LA0LD_0RG1RB_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1LD---_1RA1RA_1RA0RD_0LG1LB_1LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3451_08 : ~halts (TM_from_str "1RB1LE_1LB0RC_1RA0LD_1LC0LF_1RG0LC_1LE1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB0LC_1LA0RD_1RC0RF_1LG0RC_1RE1RG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3451_09 : ~halts (TM_from_str "1RB1LE_1LB1LC_1RD1RC_---0RA_1RF1LF_0LG0LE_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB1RC_1LD1LC_---0LA_1LF1RF_0RG0RE_0LC1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3451_10 : ~halts (TM_from_str "1RB1LE_1LB1RC_---0RD_1LE0RE_1LF0LA_0RF1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB1LC_---0LD_1RE0LE_1RF0RA_0LF1RG_1RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3451_11 : ~halts (TM_from_str "1RB1LE_1LC0LG_1RD1LC_1LA0RC_1LF0LB_---0LB_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RG_1LD1RC_1RA0LC_1RF0RB_---0RB_0LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3451_12 : ~halts (TM_from_str "1RB1LE_1LC0RA_0LG1LD_1LE0LB_1RB0LF_0RC0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_0RG1RD_1RE0RB_1LB0RF_0LC0RA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3451_13 : ~halts (TM_from_str "1RB1LE_1LC0RD_0LG1LD_0RA0LD_1LF0LB_1RC0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_0RG1RD_0LA0RD_1RF0RB_1LC0RF_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3451_14 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LC_1LA1RD_0LC1LF_0LG0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RC_1RA1LD_0RC1RF_0RG0RA_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3451_15 : ~halts (TM_from_str "1RB1LE_1LC1LD_1RE0RD_1LG0LB_0LF0RC_---1LA_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RD_1LE0LD_1RG0RB_0RF0LC_---1RA_1LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3451_16 : ~halts (TM_from_str "1RB1LE_1LC1RA_1RD0LC_1LB0RB_---0LF_0LB0LG_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LA_1LD0RC_1RB0LB_---0RF_0RB0RG_1LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3451_17 : ~halts (TM_from_str "1RB1LE_1LC1RC_1RD1LC_1LA0RC_1LF0LG_---0LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LC_1LD1RC_1RA0LC_1RF0RG_---0RG_1RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3451_18 : ~halts (TM_from_str "1RB1LE_1LC1RF_1RD0LC_1LE0RB_0LB0LE_1RG1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LF_1LD0RC_1RE0LB_0RB0RE_1LG1LA_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3451_19 : ~halts (TM_from_str "1RB1LE_1RC0LE_0RD0RF_0LE---_1LA1LB_1RC1RG_0RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RE_0LD0LF_0RE---_1RA1RB_1LC1LG_0LE0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3451_20 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD0RA_1LC0RF_0LA0LE_1RD0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RE_1LD0LA_1RC0LF_0RA0RE_1LD0LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3451_21 : ~halts (TM_from_str "1RB1LE_1RC0LF_1LD1RF_1LA0LE_1RG0LD_0RA1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_1RD1LF_1RA0RE_1LG0RD_0LA1LA_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3451_22 : ~halts (TM_from_str "1RB1LE_1RC0LF_1RD0RB_1LE0LA_1LG1LB_1RA0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_1LD0LB_1RE0RA_1RG1RB_1LA0RA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3451_23 : ~halts (TM_from_str "1RB1LE_1RC0LG_1RD1RB_0LA1LD_1LA1LF_---0LA_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RG_1LD1LB_0RA1RD_1RA1RF_---0RA_1RD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3451_24 : ~halts (TM_from_str "1RB1LE_1RC0RD_0RD1RC_1LE1LF_1LA0LD_1LG0RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_0LD1LC_1RE1RF_1RA0RD_1RG0LE_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
