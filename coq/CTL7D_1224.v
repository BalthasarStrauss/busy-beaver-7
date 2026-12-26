(* CTL7D_1224.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1224) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1224_00 : ~halts (TM_from_str "1RB1LC_1LA0RD_1LD0LA_1RE1LA_0LA0RF_0LD1RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1RD0RA_1LE1RA_0RA0LF_0RD1LG_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1224_01 : ~halts (TM_from_str "1RB1LC_1LA0RE_0RD1LA_---0LB_1RF0RD_0RA1RG_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0LD1RA_---0RB_1LF0LD_0LA1LG_1LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1224_02 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LF_1RE0LD_1LF1RE_0RG1LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RF_1LE0RD_1RF1LE_0LG1RA_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1224_03 : ~halts (TM_from_str "1RB1LC_1LA0RF_0LD0LB_1LE0LD_1RB0RG_0RE0RC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_0RD0RB_1RE0RD_1LB0LG_0LE0LC_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1224_04 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0LA_0RE1RC_---1LB_0RG1RB_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0RA_0LE1LC_---1RB_0LG1LB_1RB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1224_05 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LE_1RA1LD_1RB0LA_0RG0LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RE_1LA1RD_1LB0RA_0LG0RD_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1224_06 : ~halts (TM_from_str "1RB1LC_1LA0RG_0LD0LD_1RE1LD_1RF1LA_---0RE_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_0RD0RD_1LE1RD_1LF1RA_---0LE_1RG0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1224_07 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0LE_0RG1RE_1LF0RD_---0LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0RE_0LG1LE_1RF0LD_---0RB_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1224_08 : ~halts (TM_from_str "1RB1LC_1LA1LE_0RD1LG_1LA0RE_0LF1LE_1RC0LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RE_0LD1RG_1RA0LE_0RF1RE_1LC0RC_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1224_09 : ~halts (TM_from_str "1RB1LC_1LA1LF_0LD---_0RE1LB_1LB0RG_1RD0LF_0LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RF_0RD---_0LE1RB_1RB0LG_1LD0RF_0RF0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1224_10 : ~halts (TM_from_str "1RB1LC_1LA1RD_0LD0LA_0RE0LF_1LB0RG_---1RD_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_0RD0RA_0LE0RF_1RB0LG_---1LD_1LF1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1224_11 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_1RB0RE_1RF1RB_---1RG_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_1LB0LE_1LF1LB_---1LG_1LD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1224_12 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RB0LE_0RB1RC_1RF1LE_---1LG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1LB0RE_0LB1LC_1LF1RE_---1RG_1RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1224_13 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RD1LA_0RF1RE_0LB1RF_1RB0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1LD1RA_0LF1LE_0RB1LF_1LB0RG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1224_14 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD0LA_1RA0RB_1RD0RF_0RG0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1LD0RA_1LA0LB_1LD0LF_0LG0RD_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1224_15 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD0LA_1RE0LG_---1LF_1RB0RD_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_1RD0RA_1LE0RG_---1RF_1LB0LD_1LF0RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1224_16 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD1LE_1RA0RA_0LF0LA_1RG---_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_1RD1RE_1LA0LA_0RF0RA_1LG---_0RD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1224_17 : ~halts (TM_from_str "1RB1LC_1LC0LB_1LD1LA_0RE1LF_1RB0RD_1RE1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RB_1RD1RA_0LE1RF_1LB0LD_1LE1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1224_18 : ~halts (TM_from_str "1RB1LC_1RC---_1RD1RG_1LE1RA_1LF0LF_0LG0LE_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1LD1LG_1RE1LA_1RF0RF_0RG0RE_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1224_19 : ~halts (TM_from_str "1RB1LC_1RC0RG_1RD0LC_1LA1LE_0LB1RF_1LB0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_1LD0RC_1RA1RE_0RB1LF_1RB0LA_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1224_20 : ~halts (TM_from_str "1RB1LC_1RC1RC_1LD0LG_1LE0RA_1RF0LC_0LD1RF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LC_1RD0RG_1RE0LA_1LF0RC_0RD1LF_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1224_21 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD1LE_1RE0RB_0LF1LC_1LG0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1LD1RE_1LE0LB_0RF1RC_1RG0RA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1224_22 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LA0RD_0RE1LG_0RF1LA_1LB---_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB1LC_1RA0LD_0LE1RG_0LF1RA_1RB---_1LB0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1224_23 : ~halts (TM_from_str "1RB1LD_0LC---_0RA0LD_1RE0LG_0RF0RC_1LG0RA_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_0LA0RD_1LE0RG_0LF0LC_1RG0LA_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1224_24 : ~halts (TM_from_str "1RB1LD_0LC0RC_1LA1RC_0LE1LF_0RC0LE_0LA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1RA1LC_0RE1RF_0LC0RE_0RA0RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
