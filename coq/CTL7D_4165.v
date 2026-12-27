(* CTL7D_4165.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4165) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4165_00 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RD_0LE0LA_1RC0LF_0LD1RG_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LD_0RE0RA_1LC0RF_0RD1LG_0RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4165_01 : ~halts (TM_from_str "1RB0LG_0RC---_1LD0RE_1LE0LA_1RF1LD_1LG0RD_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1RD0LE_1RE0RA_1LF1RD_1RG0LD_0RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4165_02 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD1LG_1LE0RG_1RB0LF_1LG---_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD1RG_1RE0LG_1LB0RF_1RG---_1LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4165_03 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD1LE_1RE0RB_1LC1RF_---0LC_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD1RE_1LE0LB_1RC1LF_---0RC_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4165_04 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD0RA_0LE---_0LA1LF_1LG1RB_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LF_1LD0LA_0RE---_0RA1RF_1RG1LB_1RE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4165_05 : ~halts (TM_from_str "1RB0LG_0RC1LC_1RD1LC_0RE0LF_1LA1RD_---1RE_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RC_1LD1RC_0LE0RF_1RA1LD_---1LE_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4165_06 : ~halts (TM_from_str "1RB0LG_0RC1LE_1LB0RD_1RC1LD_1LE1RF_---1LA_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RE_1RB0LD_1LC1RD_1RE1LF_---1RA_1RD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4165_07 : ~halts (TM_from_str "1RB0LG_1LB1LC_1RD1RA_1LA1RE_0RC1RF_1RA---_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB1RC_1LD1LA_1RA1LE_0LC1LF_1LA---_0RA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4165_08 : ~halts (TM_from_str "1RB0LG_1LC0LA_1RE1RD_---0RB_0RA1RF_1LB0RC_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RA_1LE1LD_---0LB_0LA1LF_1RB0LC_1LC1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4165_09 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LG0LD_0RE---_0RF0RB_0RB1RE_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RG0RD_0LE---_0LF0LB_0LB1LE_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4165_10 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RD1RC_1RE0RA_1LF1LB_---1LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1LD1LC_1LE0LA_1RF1RB_---1RG_1RA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4165_11 : ~halts (TM_from_str "1RB0LG_1LC0RB_0LE1LD_0LE1LG_1RA1LF_---0LA_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_0RE1RD_0RE1RG_1LA1RF_---0RA_0RA0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4165_12 : ~halts (TM_from_str "1RB0LG_1LC0RC_1LE1RD_0RB1RC_---1LF_1LA0LA_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1RE1LD_0LB1LC_---1RF_1RA0RA_1RF1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4165_13 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LF1LD_1RB1LC_1LD1RD_1RD0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RF1RD_1LB1RC_1RD1LD_1LD0RA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4165_14 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF0LD_0LE---_1RF0RB_1LA0RC_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF0RD_0RE---_1LF0LB_1RA0LC_1RB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4165_15 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF0LD_0LE1LD_0RB1LA_1LA---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF0RD_0RE1RD_0LB1RA_1RA---_1RD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4165_16 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF0LD_1LA1LD_0RB1LA_0RD---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF0RD_1RA1RD_0LB1RA_0LD---_1RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4165_17 : ~halts (TM_from_str "1RB0LG_1LC1LE_0LD1LC_1RA0LA_0RE0RF_---0RC_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RE_0RD1RC_1LA0RA_0LE0LF_---0LC_0RE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4165_18 : ~halts (TM_from_str "1RB0LG_1LC1RD_0LE0RB_0RB1RA_---1LF_0LA1LF_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_0RE0LB_0LB1LA_---1RF_0RA1RF_0RF1RC") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4165_19 : ~halts (TM_from_str "1RB0LG_1LC1RE_0LE1RD_---1RC_1LE0RF_1LG1RB_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_0RE1LD_---1LC_1RE0LF_1RG1LB_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4165_20 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RA_1RG0LE_1LF0LE_0LG0LF_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD1LA_1LG0RE_1RF0RE_0RG0RF_1LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4165_21 : ~halts (TM_from_str "1RB0LG_1RC---_1RD1LE_1RE1RF_1LC0RE_1RG1LF_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD1RE_1LE1LF_1RC0LE_1LG1RF_0RF0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4165_22 : ~halts (TM_from_str "1RB0LG_1RC0LF_1LD0RB_0LA1LE_1RA1LD_0RE0LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_1RD0LB_0RA1RE_1LA1RD_0LE0RB_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4165_23 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD0RF_1RG1LE_1RB0LE_---1RE_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RD0LF_1LG1RE_1LB0RE_---1LE_0LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4165_24 : ~halts (TM_from_str "1RB0LG_1RC0RE_1RD1LA_1LE0LF_1RB0LD_0LG1LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1LD1RA_1RE0RF_1LB0RD_0RG1RD_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
