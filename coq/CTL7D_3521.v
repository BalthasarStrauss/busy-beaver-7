(* CTL7D_3521.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3521) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3521_00 : ~halts (TM_from_str "1RB1RE_1RC0RF_0RD0RC_1RE0RA_1LB1LF_0LG1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LF_0LD0LC_1LE0LA_1RB1RF_0RG1RG_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3521_01 : ~halts (TM_from_str "1RB1RE_1RC1LD_0LD1LA_1LB1LE_1LF0RA_---0LG_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_0RD1RA_1RB1RE_1RF0LA_---0RG_0RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3521_02 : ~halts (TM_from_str "1RB1RE_1RC1LE_1RD0RG_0LE1RF_1RF0LB_1LB0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RE_1LD0LG_0RE1LF_1LF0RB_1RB0LA_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3521_03 : ~halts (TM_from_str "1RB1RE_1RC1RD_1RD1LC_1LE0RF_1RA0LC_1RG1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LD_1LD1RC_1RE0LF_1LA0RC_1LG1RF_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3521_04 : ~halts (TM_from_str "1RB1RF_0LC---_1RA1LD_1LE0LD_1LC0RC_1RG0RG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1LA1RD_1RE0RD_1RC0LC_1LG0LG_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3521_05 : ~halts (TM_from_str "1RB1RF_0LC0LG_1RE0LD_1LC0LC_1RG0RF_1RE---_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RG_1LE0RD_1RC0RC_1LG0LF_1LE---_1RD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3521_06 : ~halts (TM_from_str "1RB1RF_0LC1LE_0RA1LD_1LE1LG_1RA0LB_1LB1RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RE_0LA1RD_1RE1RG_1LA0RB_1RB1LC_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3521_07 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RE_1LB0LG_---0RA_1RA1RG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD1LE_1RB0RG_---0LA_1LA1LG_1LA1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3521_08 : ~halts (TM_from_str "1RB1RF_0RC0RF_1LD1RG_0LE0RE_1RF0LC_0RA1LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LF_1RD1LG_0RE0LE_1LF0RC_0LA1RE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3521_09 : ~halts (TM_from_str "1RB1RF_0RC1LE_1RD0LB_1LB0RA_0LB0LC_0RG1RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RE_1LD0RB_1RB0LA_0RB0RC_0LG1LD_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3521_10 : ~halts (TM_from_str "1RB1RF_0RC1LE_1RD1RD_1LB0RA_0LB0LC_0RG1RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RE_1LD1LD_1RB0LA_0RB0RC_0LG1LD_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3521_11 : ~halts (TM_from_str "1RB1RF_1LB0RC_---1LD_1LE0LE_1RA0LD_1LF0RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB0LC_---1RD_1RE0RE_1LA0RD_1RF0LG_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3521_12 : ~halts (TM_from_str "1RB1RF_1LB0RC_1RE0RD_1LA1LD_1LD---_0RE0LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB0LC_1LE0LD_1RA1RD_1RD---_0LE0RG_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3521_13 : ~halts (TM_from_str "1RB1RF_1LC---_0LA1LD_1LE1RE_1RA0LC_1RG0RE_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0RA1RD_1RE1LE_1LA0RC_1LG0LE_0RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3521_14 : ~halts (TM_from_str "1RB1RF_1LC0LC_0LD1LB_0RE0RG_0RA---_1RD0RA_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_0RD1RB_0LE0LG_0LA---_1LD0LA_1LG1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3521_15 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RD0LB_1RA0RC_1LB1LB_1RG---_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_1LD0RB_1LA0LC_1RB1RB_1LG---_1LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3521_16 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RD0LB_1RA0RC_1RE1LB_0RG---_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_1LD0RB_1LA0LC_1LE1RB_0LG---_0LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3521_17 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RD0LB_1RA0RC_1RE1LB_1RG---_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_1LD0RB_1LA0LC_1LE1RB_1LG---_1LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3521_18 : ~halts (TM_from_str "1RB1RF_1LC0LF_---1LD_0LE1LB_1RD1LE_1LG1LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RF_---1RD_0RE1RB_1LD1RE_1RG1RD_0LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3521_19 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE1LD_0LC---_0RB0RF_1RG0LC_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE1RD_0RC---_0LB0LF_1LG0RC_0LC0LG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3521_20 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LA0LB_0RA0RE_1RB---_0LG0LF_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_1RA0RB_0LA0LE_1LB---_0RG0RF_1LB1RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3521_21 : ~halts (TM_from_str "1RB1RF_1LC0RD_1RE1LD_0LC0RG_0LA---_0RA1LD_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_1LE1RD_0RC0LG_0RA---_0LA1RD_1LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3521_22 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LD1LC_1LA1LD_1RF0LG_---1RG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0RD1RC_1RA1RD_1LF0RG_---1LG_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3521_23 : ~halts (TM_from_str "1RB1RF_1LC0RE_0LE0LD_1LC1LC_1LF0LC_1RG---_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0RE0RD_1RC1RC_1RF0RC_1LG---_0LE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3521_24 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RA1RD_0LD1LE_1LB0LE_0RE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0LA1LD_0RD1RE_1RB0RE_0LE1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
