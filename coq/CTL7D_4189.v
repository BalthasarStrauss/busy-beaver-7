(* CTL7D_4189.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4189) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4189_00 : ~halts (TM_from_str "1RB---_0LC0LC_1LE1LD_1LB0LD_1RF0RG_1RD0RE_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RC_1RE1RD_1RB0RD_1LF0LG_1LD0LE_0RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4189_01 : ~halts (TM_from_str "1RB---_0LC0LG_1LD1LC_1RE1LB_0RF1RE_1LC0RE_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RG_1RD1RC_1LE1RB_0LF1LE_1RC0LE_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4189_02 : ~halts (TM_from_str "1RB---_0LC0RE_1LF0RD_0RE0LC_1RC1LA_1LG1LC_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_1RF0LD_0LE0RC_1LC1RA_1RG1RC_1RA1RB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4189_03 : ~halts (TM_from_str "1RB---_0LC0RG_1RE0LD_1LB1LG_0RF1RA_1RB0RC_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LG_1LE0RD_1RB1RG_0LF1LA_1LB0LC_1RD1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4189_04 : ~halts (TM_from_str "1RB---_0LC1LB_1LE1LD_0LB1RF_1RD0RG_0LE0RA_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RB_1RE1RD_0RB1LF_1LD0LG_0RE0LA_1LE0LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4189_05 : ~halts (TM_from_str "1RB---_0LC1LE_1RD1LC_1RF1LB_0RF0RD_0LA1RG_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RE_1LD1RC_1LF1RB_0LF0LD_0RA1LG_1RB1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4189_06 : ~halts (TM_from_str "1RB---_0LC1RD_1RE1RD_0RC1RG_1LF1LE_1LA0LE_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_1LE1LD_0LC1LG_1RF1RE_1RA0RE_0LE1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4189_07 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RA_0RE0LG_1RF1RF_1RC0LF_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LA_0LE0RG_1LF1LF_1LC0RF_0RB1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4189_08 : ~halts (TM_from_str "1RB---_0RC0LG_1RD0LF_1RE1RA_1LF1RG_1LC0LC_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_1LD0RF_1LE1LA_1RF1LG_1RC0RC_1LE0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4189_09 : ~halts (TM_from_str "1RB---_0RC0RA_1LD1RE_0LD1LE_1RF0LG_0RA0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_1RD1LE_0RD1RE_1LF0RG_0LA0RG_1LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4189_10 : ~halts (TM_from_str "1RB---_0RC0RB_0LD0LG_1RE0LA_1LE0LF_1LD0RA_1LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0RD0RG_1LE0RA_1RE0RF_1RD0LA_1RG1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4189_11 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0LG_0LE---_0LA0LF_1RA0LB_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0RG_0RE---_0RA0RF_1LA0RB_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4189_12 : ~halts (TM_from_str "1RB---_0RC0RE_0RD0LG_1LA0RC_1LF0RA_0LG1LC_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0LD0RG_1RA0LC_1RF0LA_0RG1RC_0RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4189_13 : ~halts (TM_from_str "1RB---_0RC0RF_1LC1LD_0LE1LG_1RF0LG_0RB0LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RC1RD_0RE1RG_1LF0RG_0LB0RG_1RB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4189_14 : ~halts (TM_from_str "1RB---_0RC1LD_1LA0LF_0LE0RE_1LG1RF_1LB0RG_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RD_1RA0RF_0RE0LE_1RG1LF_1RB0LG_0RB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4189_15 : ~halts (TM_from_str "1RB---_0RC1LE_0RD0LF_1RE0LA_1LC0LE_1LE0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_0LD0RF_1LE0RA_1RC0RE_1RE0LG_1LF0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4189_16 : ~halts (TM_from_str "1RB---_0RC1LG_1LD1RG_0LE0LD_1RF0LC_1LC0LD_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1RD1LG_0RE0RD_1LF0RC_1RC0RD_0LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4189_17 : ~halts (TM_from_str "1RB---_0RC1LG_1RD1LF_1RE0RD_1LE0LC_1LF1LA_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1LD1RF_1LE0LD_1RE0RC_1RF1RA_1LC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4189_18 : ~halts (TM_from_str "1RB---_0RC1RA_1RD1RB_1RE0RG_1RF0LC_1LG0LF_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1LD1LB_1LE0LG_1LF0RC_1RG0RF_1LE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4189_19 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0LG_1RE0LC_1RF0RD_1RC0RA_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RD0RG_1LE0RC_1LF0LD_1LC0LA_0RC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4189_20 : ~halts (TM_from_str "1RB---_0RC1RB_1LD0RG_0LD1LE_1LF1LD_1RG1LG_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LB_1RD0LG_0RD1RE_1RF1RD_1LG1RG_1RA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4189_21 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0LE_0RE0RD_1RA1LF_0LG1LB_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0RE_0LE0LD_1LA1RF_0RG1RB_0RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4189_22 : ~halts (TM_from_str "1RB---_0RC1RD_1LA0LG_1LE1RA_1LF0LF_1LB0LE_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LD_1RA0RG_1RE1LA_1RF0RF_1RB0RE_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4189_23 : ~halts (TM_from_str "1RB---_0RC1RG_1LD1RF_1LE1LC_1LA1LF_0LD0RB_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1RD1LF_1RE1RC_1RA1RF_0RD0LB_1RG0LC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4189_24 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0LE_1LE0LF_1LC0LD_0RD1RA_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1LD0RE_1RE0RF_1RC0RD_0LD1LA_0LC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
