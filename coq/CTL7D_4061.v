(* CTL7D_4061.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4061) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4061_00 : ~halts (TM_from_str "1RB1RE_1RC1RA_1LD1LF_1LE0LD_0RA0LD_---0LG_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LA_1RD1RF_1RE0RD_0LA0RD_---0RG_1LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4061_01 : ~halts (TM_from_str "1RB1RF_0LC1LA_1RD1LC_1RE0LD_1RA0RG_1LE1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RA_1LD1RC_1LE0RD_1LA0LG_1RE1LF_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4061_02 : ~halts (TM_from_str "1RB1RF_0LC1LE_0RA1LD_0RE0LB_1LD1RA_0RG---_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RE_0LA1RD_0LE0RB_1RD1LA_0LG---_1LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4061_03 : ~halts (TM_from_str "1RB1RF_0LC1LE_0RA1LD_0RE0LB_1LD1RA_0RG---_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RE_0LA1RD_0LE0RB_1RD1LA_0LG---_1LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4061_04 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD1LG_1LE0LE_0RA0LD_0RA0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD1RG_1RE0RE_0LA0RD_0LA0RB_1LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4061_05 : ~halts (TM_from_str "1RB1RF_0RC0LE_0RD0LA_1LE1LB_1LF0LC_1LB1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RE_0LD0RA_1RE1RB_1RF0RC_1RB1RG_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4061_06 : ~halts (TM_from_str "1RB1RF_0RC1LE_1RD1RB_1LB0RE_0LA0RG_0LB---_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RE_1LD1LB_1RB0LE_0RA0LG_0RB---_1LF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4061_07 : ~halts (TM_from_str "1RB1RF_0RC1LF_1LC1RD_1RG1RE_1LA0RE_---1LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RF_1RC1LD_1LG1LE_1RA0LE_---1RG_1LA0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4061_08 : ~halts (TM_from_str "1RB1RF_0RC1RE_1LD1LD_1LE0LC_1RA0LD_0LF1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LE_1RD1RD_1RE0RC_1LA0RD_0RF1LG_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4061_09 : ~halts (TM_from_str "1RB1RF_0RC1RG_1RD1RB_1LE---_0LF1LF_1LA1LE_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LG_1LD1LB_1RE---_0RF1RF_1RA1RE_1LF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4061_10 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LD0LC_0RE1LB_1RE0RB_0RG---_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0RD0RC_0LE1RB_1LE0LB_0LG---_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4061_11 : ~halts (TM_from_str "1RB1RF_1LC0LA_1RE1LD_0LC0RG_0RA---_0RD1RC_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_1LE1RD_0RC0LG_0LA---_0LD1LC_0RC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4061_12 : ~halts (TM_from_str "1RB1RF_1LC0LB_0RA0LD_1LE1RG_0LC0LA_0RC0RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_0LA0RD_1RE1LG_0RC0RA_0LC0LD_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4061_13 : ~halts (TM_from_str "1RB1RF_1LC0LG_---1LD_1RE1LG_0RF1RA_1LD1RE_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_---1RD_1LE1RG_0LF1LA_1RD1LE_0RD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4061_14 : ~halts (TM_from_str "1RB1RF_1LC0LG_0RB1LD_1LE0RA_1RD1RB_---1RE_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_0LB1RD_1RE0LA_1LD1LB_---1LE_1LE1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4061_15 : ~halts (TM_from_str "1RB1RF_1LC0RA_---1LD_1LE1LC_1RF0LE_1LG1RG_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_---1RD_1RE1RC_1LF0RE_1RG1LG_1LD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4061_16 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RA1RD_0LB1LE_1LB0LE_0RC1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0LA1LD_0RB1RE_1RB0RE_0LC1LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4061_17 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RA1RD_1RF1LE_1LB0LE_0RC0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0LA1LD_1LF1RE_1RB0RE_0LC0RG_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4061_18 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LE0RD_1LF1LB_1RA0LC_1RG0RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_0RE0LD_1RF1RB_1LA0RC_1LG0LC_---0LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4061_19 : ~halts (TM_from_str "1RB1RF_1LC0RG_1RA1LD_1LE1LF_1RA1LE_1RD0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_1LA1RD_1RE1RF_1LA1RE_1LD0RC_---1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4061_20 : ~halts (TM_from_str "1RB1RF_1LC1LA_1LD0LB_0RE---_0RG1RA_1LB0RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1RD0RB_0LE---_0LG1LA_1RB0LE_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4061_21 : ~halts (TM_from_str "1RB1RF_1LC1LA_1LD0LB_1RE---_---1LF_1LB0RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RA_1RD0RB_1LE---_---1RF_1RB0LG_0LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4061_22 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD1LC_0RB0LD_---0RA_1RG1RF_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD1RC_0LB0RD_---0LA_1LG1LF_0LA0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4061_23 : ~halts (TM_from_str "1RB1RF_1LC1RE_1RE1LD_1LC0LC_0RG0RA_1RA0RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1LE1RD_1RC0RC_0LG0LA_1LA0LB_---1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4061_24 : ~halts (TM_from_str "1RB1RF_1LC1RF_1RB1LD_0RE0LC_---1LB_0RA0RG_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_1LB1RD_0LE0RC_---1RB_0LA0LG_0LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
