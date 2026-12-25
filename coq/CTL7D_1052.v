(* CTL7D_1052.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1052) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1052_00 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0RG_0RB1LC_1RF0LC_1RB1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0LG_0LB1RC_1LF0RC_1LB1RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1052_01 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0RG_0RB1LC_1RF0LC_1RB1LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0LG_0LB1RC_1LF0RC_1LB1RB_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1052_02 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1LB_0LF0LA_1LF0RA_1RA1LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1RB_0RF0RA_1RF0LA_1LA1RG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1052_03 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1LB_0LF0LA_1LF0RA_1RA1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1RB_0RF0RA_1RF0LA_1LA1RG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1052_04 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1LB_0LF0LA_1LF0RA_1RA1LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1RB_0RF0RA_1RF0LA_1LA1RG_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1052_05 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RB_0LG0RE_1RD0LF_1LE0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1LB_0RG0LE_1LD0RF_1RE0RA_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1052_06 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RC_0RE0LA_1RG1LF_1LE0RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1LC_0LE0RA_1LG1RF_1RE0LB_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1052_07 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RC_1LC0LA_---0RF_1LG0RC_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1LC_1RC0RA_---0LF_1RG0LC_0RG0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1052_08 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RC_1LC0LA_---0RF_1LG0RC_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1LC_1RC0RA_---0LF_1RG0LC_1RF1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1052_09 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RG_1LE1LA_1RF0LC_1RB1RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1LG_1RE1RA_1LF0RC_1LB1LF_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1052_10 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LC0RA_1LA0LA_1LE1RF_1RG1RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RC0LA_1RA0RA_1RE1LF_1LG1LD_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1052_11 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1LF_1LE0RG_1RF1LE_1RA0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1LD1RF_1RE0LG_1LF1RE_1LA0RG_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1052_12 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1RA_0LE0LF_1RC1LE_---1LG_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1LD1LA_0RE0RF_1LC1RE_---1RG_0RC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1052_13 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1RA_1LE0LG_0LF1LE_0RB0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1LD1LA_1RE0RG_0RF1RE_0LB0RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1052_14 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1RB_1LA0LA_---1RF_1RG0RG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1LD1LB_1RA0RA_---1LF_1LG0LG_0LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1052_15 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1RE_1LA0LA_0RF1RB_---1RG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1LD1LE_1RA0RA_0LF1LB_---1LG_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1052_16 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1RF_1LA0LA_---1RB_1LG1RG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1LD1LF_1RA0RA_---1LB_1RG1LG_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1052_17 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1RF_1LA0LA_---1RB_1LG1RG_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1LD1LF_1RA0RA_---1LB_1RG1LG_0LA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1052_18 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1RG_1LA0LA_---0LF_0RA1RC_1LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1LD1LG_1RA0RA_---0RF_0LA1LC_1RF1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1052_19 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LA0RA_0LG0LE_1LC0LA_0RB---_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_0RA0LA_0RG0RE_1RC0RA_0LB---_1LE0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1052_20 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LA1LG_0LG0LE_0RA---_1LG0LF_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_0RA1RG_0RG0RE_0LA---_1RG0RF_1RC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1052_21 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LD0RE_0LA1LA_---1RC_1RG0LB_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_0RD0LE_0RA1RA_---1LC_1LG0RB_1LB1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1052_22 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LD0RG_1RB0RE_1LF0LF_0LA---_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_0RD0LG_1LB0LE_1RF0RF_0RA---_1LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1052_23 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LD0RG_1RB0RE_1LF0LF_0LA---_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_0RD0LG_1LB0LE_1RF0RF_0RA---_1LD1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1052_24 : ~halts (TM_from_str "1RB1LD_1RC0RF_0LD1RF_1LE0LA_1LA1RE_1RE0RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_0RD1LF_1RE0RA_1RA1LE_1LE0LG_---1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
