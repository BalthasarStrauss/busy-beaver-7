(* CTL7D_1047.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1047) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1047_00 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LD0RF_0LE1LE_1RG1LA_0LD1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_0RD0LF_0RE1RE_1LG1RA_0RD1LA_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1047_01 : ~halts (TM_from_str "1RB1LD_1RC0LF_0RD0RE_1LB0LA_1LE1RA_---1LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_0LD0LE_1RB0RA_1RE1LA_---1RG_0RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1047_02 : ~halts (TM_from_str "1RB1LD_1RC0LF_0RD0RE_1LB0LA_1LE1RA_---1LG_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_0LD0LE_1RB0RA_1RE1LA_---1RG_1RC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1047_03 : ~halts (TM_from_str "1RB1LD_1RC0LF_0RD0RE_1LB0LA_1LE1RA_---1LG_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_0LD0LE_1RB0RA_1RE1LA_---1RG_1RD0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1047_04 : ~halts (TM_from_str "1RB1LD_1RC0LF_0RD1LF_1LE0RC_0LA1LG_0LB1RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_0LD1RF_1RE0LC_0RA1RG_0RB1LE_---1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1047_05 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA0RD_0RE0LE_1LC0LG_---1RB_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RA0LD_0LE0RE_1RC0RG_---1LB_1LD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1047_06 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA1LE_0LF0LA_---1LB_0LG0LE_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RA1RE_0RF0RA_---1RB_0RG0RE_1LG0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1047_07 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LD0RA_1RF1LE_---0RC_1LA0LG_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RD0LA_1LF1RE_---0LC_1RA0RG_1LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1047_08 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LD0RB_---1LE_1LG1LF_1LB1RA_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RD0LB_---1RE_1RG1RF_1RB1LA_1RA0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1047_09 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LD0RG_0LC0LE_1RB0LF_0LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RD0LG_0RC0RE_1LB0RF_0RB1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1047_10 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LD1RG_0LA1LE_0RE0RB_0LC1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RD1LG_0RA1RE_0LE0LB_0RC1LF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1047_11 : ~halts (TM_from_str "1RB1LD_1RC0LF_1RD0RG_0LE0LD_0RC1LA_---1LB_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1LD0LG_0RE0RD_0LC1RA_---1RB_1LG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1047_12 : ~halts (TM_from_str "1RB1LD_1RC0LF_1RD0RG_1RE1RB_0LE1RF_1LA1LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1LD0LG_1LE1LB_0RE1LF_1RA1RB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1047_13 : ~halts (TM_from_str "1RB1LD_1RC0LF_1RD0RG_1RE1RB_1LA0LF_1LA1LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1LD0LG_1LE1LB_1RA0RF_1RA1RB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1047_14 : ~halts (TM_from_str "1RB1LD_1RC0LF_1RD0RG_1RE1RB_1LE0LF_1LA1LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1LD0LG_1LE1LB_1RE0RF_1RA1RB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1047_15 : ~halts (TM_from_str "1RB1LD_1RC0LF_1RD0RG_1RE1RB_1LE1RF_1LA1LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1LD0LG_1LE1LB_1RE1LF_1RA1RB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1047_16 : ~halts (TM_from_str "1RB1LD_1RC0LF_1RD1RB_1LE1LF_1LA0RA_---1LG_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1LD1LB_1RE1RF_1RA0LA_---1RG_1LE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1047_17 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA1RB_---0LE_0RB0LF_1RB1LB_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_0RA1LB_---0RE_0LB0RF_1LB1RB_1RF1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1047_18 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LA1RF_---0LE_1LC0LB_1LG0RC_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_0RA1LF_---0RE_1RC0RB_1RG0LC_1LF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1047_19 : ~halts (TM_from_str "1RB1LD_1RC0LG_0LD0LG_1LA0RE_1RF1LC_0RD0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_0RD0RG_1RA0LE_1LF1RC_0LD0LA_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1047_20 : ~halts (TM_from_str "1RB1LD_1RC0LG_0RD0RB_0LE1LF_0LA1LE_1RB---_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_0LD0LB_0RE1RF_0RA1RE_1LB---_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1047_21 : ~halts (TM_from_str "1RB1LD_1RC0LG_0RD1RE_1LB1RF_1LA0RF_1RC0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_0LD1LE_1RB1LF_1RA0LF_1LC0RC_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1047_22 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LA---_0LE0LB_1RF0RA_0RE0LB_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_1RA---_0RE0RB_1LF0LA_0LE0RB_0RD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1047_23 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LA---_0LE0LE_1LF0LD_1RG1RA_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_1RA---_0RE0RE_1RF0RD_1LG1LA_0LE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1047_24 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LA0RE_1LB1LD_1RC0RF_0LA1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_1RA0LE_1RB1RD_1LC0LF_0RA1RF_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
