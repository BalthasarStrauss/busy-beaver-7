(* CTL7D_2205.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2205) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2205_00 : ~halts (TM_from_str "1RB1RG_1RC1LB_1LD0RB_1RD1LE_1LA0LF_1LB0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RB_1RD0LB_1LD1RE_1RA0RF_1RB0RG_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2205_01 : ~halts (TM_from_str "1RB1RG_1RC1LB_1LD0RD_1RF0LE_1RB0LB_1LE1RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RB_1RD0LD_1LF0RE_1LB0RB_1RE1LA_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2205_02 : ~halts (TM_from_str "1RB1RG_1RC1LB_1LD0RD_1RF0LE_1RB0LB_1LE1RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RB_1RD0LD_1LF0RE_1LB0RB_1RE1LA_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2205_03 : ~halts (TM_from_str "1RB1RG_1RC1LB_1LD1LA_0LE0LD_1LF1LE_1RA---_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RB_1RD1RA_0RE0RD_1RF1RE_1LA---_0LF1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2205_04 : ~halts (TM_from_str "1RB1RG_1RC1LB_1LD1RA_0LE0LD_1RF1LE_0RC1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RB_1RD1LA_0RE0RD_1LF1RE_0LC1LF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2205_05 : ~halts (TM_from_str "1RB1RG_1RC1LB_1LD1RA_1LE0LD_0LF0LE_1RF0RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RB_1RD1LA_1RE0RD_0RF0RE_1LF0LC_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2205_06 : ~halts (TM_from_str "1RB1RG_1RC1LB_1RD0LE_0LB0RA_0LA0LF_1RB1LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RB_1LD0RE_0RB0LA_0RA0RF_1LB1RC_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2205_07 : ~halts (TM_from_str "1RB1RG_1RC1LB_1RD0RB_0LE0LF_0LF1LE_1RA1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RB_1LD0LB_0RE0RF_0RF1RE_1LA1RF_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2205_08 : ~halts (TM_from_str "1RB1RG_1RC1LB_1RD0RB_1LE1RA_1LF0LE_1LB0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RB_1LD0LB_1RE1LA_1RF0RE_1RB0RF_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2205_09 : ~halts (TM_from_str "1RB1RG_1RC1LC_0LD0RE_1RG1LC_---1LF_1LB0RB_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RC_0RD0LE_1LG1RC_---1RF_1RB0LB_0LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2205_10 : ~halts (TM_from_str "1RB1RG_1RC1LC_1LD0RC_1RA0LE_1LD1LF_0RA0LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RC_1RD0LC_1LA0RE_1RD1RF_0LA0RD_1LD---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2205_11 : ~halts (TM_from_str "1RB1RG_1RC1LC_1LD0RF_0LE0RB_0LF0RA_1RA0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RC_1RD0LF_0RE0LB_0RF0LA_1LA0RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2205_12 : ~halts (TM_from_str "1RB1RG_1RC1LC_1RD1LB_1LE1LF_---0LF_1LG1RA_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RC_1LD1RB_1RE1RF_---0RF_1RG1LA_0RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2205_13 : ~halts (TM_from_str "1RB1RG_1RC1LC_1RD1LB_1LE1RG_---0LF_1LG1RA_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RC_1LD1RB_1RE1LG_---0RF_1RG1LA_0RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2205_14 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LB---_1LF0RE_0LE1LC_0RA0LD_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RD_0RB---_1RF0LE_0RE1RC_0LA0RD_1LF0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2205_15 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LB---_1LE0LB_0RF0LD_1RE1LG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RD_1RB---_1RE0RB_0LF0RD_1LE1RG_0LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2205_16 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LB---_1LE0LB_0RF0LD_1RE1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RD_1RB---_1RE0RB_0LF0RD_1LE1LG_0LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2205_17 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LB0RE_0LA0LB_0RB1RF_---0RA_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RD_1RB0LE_0RA0RB_0LB1LF_---0LA_1RB1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2205_18 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LB0RE_1RG0LC_1RF---_1RG0RD_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RD_1RB0LE_1LG0RC_1LF---_1LG0LD_0LA1RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2205_19 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LD---_0LB0LE_1RF0RC_1RA0LD_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RD_1RD---_0RB0RE_1LF0LC_1LA0RD_0LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2205_20 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LD0LG_1RE1LB_0RG0RF_---1RA_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RD_1RD0RG_1LE1RB_0LG0LF_---1LA_0LB0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2205_21 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LD0RF_0LA1LE_1LG1LB_---1RD_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RD_1RD0LF_0RA1RE_1RG1RB_---1LD_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2205_22 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LD0RG_0LG0LE_0LD1LF_0LD---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RD_1RD0LG_0RG0RE_0RD1RF_0RD---_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2205_23 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LD1RG_1LG1LE_1LB0LF_1LE---_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RD_1RD1LG_1RG1RE_1RB0RF_1RE---_0RB0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2205_24 : ~halts (TM_from_str "1RB1RG_1RC1LD_1RD---_1LE1LF_1LA0LD_1RA1LA_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RD_1LD---_1RE1RF_1RA0RD_1LA1RA_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
