(* CTL7D_3782.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3782) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3782_00 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD---_0LE0LD_1RE0RA_1LD1LF_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD---_0RE0RD_1LE0LA_1RD1RF_1LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3782_01 : ~halts (TM_from_str "1RB0LG_0LB1LC_0LD1LC_1RE1LA_0RF0LB_1LA0RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB1RC_0RD1RC_1LE1RA_0LF0RB_1RA0LC_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3782_02 : ~halts (TM_from_str "1RB0LG_0LB1LC_0RD1LD_0LE1LD_1RF0LF_1RA1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB1RC_0LD1RD_0RE1RD_1LF0RF_1LA1RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3782_03 : ~halts (TM_from_str "1RB0LG_0LC0RA_0RF1LD_0LE1LF_1LA1LC_---1LE_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_0LF1RD_0RE1RF_1RA1RC_---1RE_1LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3782_04 : ~halts (TM_from_str "1RB0LG_0LC1LA_1RD1LC_---0RE_1RF1LC_1LG1RF_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RA_1LD1RC_---0LE_1LF1RC_1RG1LF_1LB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3782_05 : ~halts (TM_from_str "1RB0LG_0LC1LC_1RD1LC_0RF0LE_---1RF_1LA0RB_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RC_1LD1RC_0LF0RE_---1LF_1RA0LB_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3782_06 : ~halts (TM_from_str "1RB0LG_0LC1LC_1RD1LC_0RF0LE_---1RF_1LA1RD_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RC_1LD1RC_0LF0RE_---1LF_1RA1LD_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3782_07 : ~halts (TM_from_str "1RB0LG_0LC1LE_1RD1LC_1LB0RC_1LF1RE_---0LA_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RE_1LD1RC_1RB0LC_1RF1LE_---0RA_1LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3782_08 : ~halts (TM_from_str "1RB0LG_0LC1RA_1LA1LD_1RE0LD_0RF0RC_1RF1LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1LA_1RA1RD_1LE0RD_0LF0LC_1LF1RC_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3782_09 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RG_0LE---_1RB0LF_0LB1RF_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0LG_0RE---_1LB0RF_0RB1LF_1RA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3782_10 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD1LA_1LE0LD_---1LF_1LA0LA_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD1RA_1RE0RD_---1RF_1RA0RA_0RC1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3782_11 : ~halts (TM_from_str "1RB0LG_0RC1LC_1LD0RA_1LE---_1RE1LF_1LA0LA_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RC_1RD0LA_1RE---_1LE1RF_1RA0RA_1RE1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3782_12 : ~halts (TM_from_str "1RB0LG_0RC1LE_1LD0RB_0LB---_0LA0LF_0RG0RF_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RE_1RD0LB_0RB---_0RA0RF_0LG0LF_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3782_13 : ~halts (TM_from_str "1RB0LG_0RC1LF_1LD0RB_0LE---_1RA1LA_0LA1LB_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RF_1RD0LB_0RE---_1LA1RA_0RA1RB_1LB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3782_14 : ~halts (TM_from_str "1RB0LG_0RC1LG_0LD1RC_1RE1RB_1LF1LA_0RC1LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RG_0RD1LC_1LE1LB_1RF1RA_0LC1RE_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3782_15 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD0RA_0LE0LC_1LF1LD_1LA0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD0LA_0RE0RC_1RF1RD_1RA0RD_0RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3782_16 : ~halts (TM_from_str "1RB0LG_1LC0LB_1RE0LD_1LB0LA_0RA0RF_0RC0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RB_1LE0RD_1RB0RA_0LA0LF_0LC0LE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3782_17 : ~halts (TM_from_str "1RB0LG_1LC0LC_1RD0LB_0RB1RE_1RF0RB_0RA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RC_1LD0RB_0LB1LE_1LF0LB_0LA1LG_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3782_18 : ~halts (TM_from_str "1RB0LG_1LC0LE_1RC0RD_1RE0RB_1LF0RA_1RA1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RE_1LC0LD_1LE0LB_1RF0LA_1LA1RF_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3782_19 : ~halts (TM_from_str "1RB0LG_1LC0LF_0LA1LD_1RE1LC_1RA1LF_1RE0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_0RA1RD_1LE1RC_1LA1RF_1LE0RF_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3782_20 : ~halts (TM_from_str "1RB0LG_1LC0LF_1LD0LD_1RE0RG_0RB1LA_0RD---_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_1RD0RD_1LE0LG_0LB1RA_0LD---_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3782_21 : ~halts (TM_from_str "1RB0LG_1LC0RC_1LE0LD_1RA0RB_1LD0LF_0RC0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1RE0RD_1LA0LB_1RD0RF_0LC0RD_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3782_22 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF1LD_1LA1LD_0RB1LA_0RD---_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF1RD_1RA1RD_0LB1RA_0LD---_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3782_23 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE1LD_1LB1LA_1RC0LB_0RC0RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE1RD_1RB1RA_1LC0RB_0LC0LD_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3782_24 : ~halts (TM_from_str "1RB0LG_1LC1RE_0LA1LD_1RE1LC_1RA1LF_1RE0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_0RA1RD_1LE1RC_1LA1RF_1LE0RF_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
