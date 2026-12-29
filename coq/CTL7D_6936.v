(* CTL7D_6936.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6936) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6936_00 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LD0LC_1LA0RF_1RC1RD_0RA1RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0RD0RC_1RA0LF_1LC1LD_0LA1LB_0RA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6936_01 : ~halts (TM_from_str "1RB1LG_1LC1RD_0LE1RD_1RF0RB_1LD1LC_---1RA_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_0RE1LD_1LF0LB_1RD1RC_---1LA_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6936_02 : ~halts (TM_from_str "1RB1LG_1LC1RE_0LD1LC_1RA0LC_---1RF_1RD0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_0RD1RC_1LA0RC_---1LF_1LD0LG_0LD1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6936_03 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LA0LD_1LE0RA_1LC0LC_0LC1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1RA0RD_1RE0LA_1RC0RC_0RC1LA_---0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6936_04 : ~halts (TM_from_str "1RB1LG_1RC0LB_1RD0LD_1RE0RB_0LE1RF_1RG---_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RB_1LD0RD_1LE0LB_0RE1LF_1LG---_1RG0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6936_05 : ~halts (TM_from_str "1RB1LG_1RC0LE_0RD1LF_1RE0LB_1LB0RC_0LA0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_0LD1RF_1LE0RB_1RB0LC_0RA0RA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6936_06 : ~halts (TM_from_str "1RB1LG_1RC0LE_0RD1LF_1RE0LB_1LB0RC_1RC0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_0LD1RF_1LE0RB_1RB0LC_1LC0RA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6936_07 : ~halts (TM_from_str "1RB1LG_1RC0RC_1LD0RF_0LE1LD_0RB0LA_0RE1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LC_1RD0LF_0RE1RD_0LB0RA_0LE1RF_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6936_08 : ~halts (TM_from_str "1RB1LG_1RC0RE_1RD0RA_1LE0RD_1RF1LE_---0RG_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1LD0LA_1RE0LD_1LF1RE_---0LG_0RG1RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6936_09 : ~halts (TM_from_str "1RB1RA_0RC0LF_1LD1RA_1LE1LB_0RA1LD_---0LG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RF_1RD1LA_1RE1RB_0LA1RD_---0RG_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6936_10 : ~halts (TM_from_str "1RB1RA_0RC0RA_0LD0RA_1RE0LF_1RF0RB_1LD1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LA_0RD0LA_1LE0RF_1LF0LB_1RD1LG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6936_11 : ~halts (TM_from_str "1RB1RA_0RC0RB_1RD1RG_1LE1LD_0RA0LF_1LD0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LB_1LD1LG_1RE1RD_0LA0RF_1RD0RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6936_12 : ~halts (TM_from_str "1RB1RA_1LB0RC_0RG0RD_1RE0LE_1LF1LE_0RA1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB0LC_0LG0LD_1LE0RE_1RF1RE_0LA1RD_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6936_13 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RA1RD_0LF0RE_0LD0RF_0RB0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LA1LD_0RF0LE_0RD0LF_0LB0RG_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6936_14 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RA1RD_0LG0RE_---0RF_0RB0LG_0LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LA1LD_0RG0LE_---0LF_0LB0RG_0RD1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6936_15 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RA1RD_0RE0LC_---0RF_0RB0LG_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LA1LD_0LE0RC_---0LF_0LB0RG_0RG1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6936_16 : ~halts (TM_from_str "1RB1RA_1LC0LF_---1LD_0LE1LG_1LF0LB_0RA0LG_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_---1RD_0RE1RG_1RF0RB_0LA0RG_1LF1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6936_17 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LB1LD_1RA0RE_0LG1LA_---0RG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1RB1RD_1LA0LE_0RG1RA_---0LG_0LC0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6936_18 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RB0LD_1LC1LD_1RA1RF_1RG0RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0LB0RD_1RC1RD_1LA1LF_1LG0LC_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6936_19 : ~halts (TM_from_str "1RB1RA_1LC1RF_1LC0LD_1RE0RE_1LA0RG_---1LD_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1RC0RD_1LE0LE_1RA0LG_---1RD_0LC0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6936_20 : ~halts (TM_from_str "1RB1RA_1LC1RF_1LC1LD_1RE0RE_0RG1LA_---0LD_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1RC1RD_1LE0LE_0LG1RA_---0RD_0LC0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6936_21 : ~halts (TM_from_str "1RB1RA_1RC0LE_1RD0RC_1LB1RD_1LG1LF_0LA1LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_1LD0LC_1RB1LD_1RG1RF_0RA1RE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6936_22 : ~halts (TM_from_str "1RB1RA_1RC1RF_1LD1LC_0RA0LE_---1LF_0LG0LC_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LF_1RD1RC_0LA0RE_---1RF_0RG0RC_0LC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6936_23 : ~halts (TM_from_str "1RB1RB_1LC0LE_1LD1LC_1RE1LG_---1RF_0RA1RE_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RE_1RD1RC_1LE1RG_---1LF_0LA1LE_0RC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6936_24 : ~halts (TM_from_str "1RB1RB_1LC0LE_1LD1LC_1RE1LG_---1RF_0RA1RE_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RE_1RD1RC_1LE1RG_---1LF_0LA1LE_0RC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
