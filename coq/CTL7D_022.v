(* CTL7D_022.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 22) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_022_00 : ~halts (TM_from_str "1RB---_1LC0LG_1RE0LD_0RE0LB_0LB1RF_0RC1RE_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1LE0RD_0LE0RB_0RB1LF_0LC1LE_1LA0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_022_01 : ~halts (TM_from_str "1RB---_1LC0RA_0LD1LC_1RE1LF_1RD0LC_1RE1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_0RD1RC_1LE1RF_1LD0RC_1LE1LG_1LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_022_02 : ~halts (TM_from_str "1RB---_1LC0RA_0RG0LD_0LE1LE_0LF1LG_0LB1LF_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_0LG0RD_0RE1RE_0RF1RG_0RB1RF_1LC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_022_03 : ~halts (TM_from_str "1RB---_1LC0RA_1RE0RD_0RB0LB_1LF0RC_0LG0LF_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LA_1LE0LD_0LB0RB_1RF0LC_0RG0RF_1RD1RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_022_04 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0LD_0LB1LG_1RF1LD_0RG0RF_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0RE0RD_0RB1RG_1LF1RD_0LG0LF_0RA0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_022_05 : ~halts (TM_from_str "1RB---_1LC0RC_0RF0LD_0LE1LF_1LB1LG_0RG1RC_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_0LF0RD_0RE1RF_1RB1RG_0LG1LC_1RE1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_022_06 : ~halts (TM_from_str "1RB---_1LC0RC_1RG0LD_1RE0LC_1RF1RE_1LC1RD_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LC_1LG0RD_1LE0RC_1LF1LE_1RC1LD_1LA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_022_07 : ~halts (TM_from_str "1RB---_1LC0RD_0LD0LC_0RE0LB_1RF1LF_0RG0RD_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RD0RC_0LE0RB_1LF1RF_0LG0LD_1LB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_022_08 : ~halts (TM_from_str "1RB---_1LC0RD_0LD0LC_0RE0LB_1RF1RA_0RG0RD_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RD0RC_0LE0RB_1LF1LA_0LG0LD_1LB1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_022_09 : ~halts (TM_from_str "1RB---_1LC0RD_0LG1LD_0RB0LE_1RA0LF_1RC1LF_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RG1RD_0LB0RE_1LA0RF_1LC1RF_1RB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_022_10 : ~halts (TM_from_str "1RB---_1LC0RD_0RA1RD_1LG0RE_1RF1RE_0LC0RC_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0LA1LD_1RG0LE_1LF1LE_0RC0LC_1RF0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_022_11 : ~halts (TM_from_str "1RB---_1LC0RD_1LA0LB_1LF1RE_0LB1RD_0LG1LG_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RA0RB_1RF1LE_0RB1LD_0RG1RG_1RG1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_022_12 : ~halts (TM_from_str "1RB---_1LC0RD_1LD0LB_0RE0LC_0LB1RF_0RG0RA_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RD0RB_0LE0RC_0RB1LF_0LG0LA_1RA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_022_13 : ~halts (TM_from_str "1RB---_1LC0RD_1LD1LA_0LF1RE_0RB0LE_0RA1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RD1RA_0RF1LE_0LB0RE_0LA1RG_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_022_14 : ~halts (TM_from_str "1RB---_1LC0RD_1LD1LA_0LG1RE_0RF0LE_1LC0RA_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RD1RA_0RG1LE_0LF0RE_1RC0LA_0LA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_022_15 : ~halts (TM_from_str "1RB---_1LC0RE_0LA0LD_1RA0LF_0RB0LG_0LE1LE_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RA0RD_1LA0RF_0LB0RG_0RE1RE_0LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_022_16 : ~halts (TM_from_str "1RB---_1LC0RE_1LA0LD_1LB1LD_1RB1RF_0RG1RB_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RA0RD_1RB1RD_1LB1LF_0LG1LB_1RD0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_022_17 : ~halts (TM_from_str "1RB---_1LC0RE_1LF0LD_1LE1LC_1RC0RC_1RG0LC_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RF0RD_1RE1RC_1LC0LC_1LG0RC_1LA0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_022_18 : ~halts (TM_from_str "1RB---_1LC0RE_1LG0LD_1RA0LC_1RF0RD_1RB0RE_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RG0RD_1LA0RC_1LF0LD_1LB0LE_1LF1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_022_19 : ~halts (TM_from_str "1RB---_1LC0RE_1RA0LD_0LC1LD_0RF1RE_1RG0LE_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1LA0RD_0RC1RD_0LF1LE_1LG0RE_0LA1RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_022_20 : ~halts (TM_from_str "1RB---_1LC0RF_1LD1LB_1RE0LG_1RC0RB_0RD0LB_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_1RD1RB_1LE0RG_1LC0LB_0LD0RB_1RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_022_21 : ~halts (TM_from_str "1RB---_1LC0RG_1LA1LD_0RE1LF_1RG0LF_0LD0LB_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RA1RD_0LE1RF_1LG0RF_0RD0RB_1LB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_022_22 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1LB_1RE1LD_1LF0RF_0RA0LG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RD1RB_1LE1RD_1RF0LF_0LA0RG_1LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_022_23 : ~halts (TM_from_str "1RB---_1LC0RG_1RB0LD_1RE0LC_0RF0RG_1RF1RA_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LB0RD_1LE0RC_0LF0LG_1LF1LA_1RD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_022_24 : ~halts (TM_from_str "1RB---_1LC0RG_1RB1LD_1LE1LC_1RF0LD_1RA0RD_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LB1RD_1RE1RC_1LF0RD_1LA0LD_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
