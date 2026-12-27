(* CTL7D_5439.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5439) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5439_00 : ~halts (TM_from_str "1RB0RG_1LB0RC_1LG0LD_1RE0LE_1RF0LG_1LE---_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB0LC_1RG0RD_1LE0RE_1LF0RG_1RE---_1LA0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5439_01 : ~halts (TM_from_str "1RB0RG_1LC0LC_1LE1LD_1LB0LG_0RF---_0RA1RF_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RC_1RE1RD_1RB0RG_0LF---_0LA1LF_1RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5439_02 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD0LB_0RE1LB_1LF1LD_1RB---_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RD0RB_0LE1RB_1RF1RD_1LB---_1LE0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5439_03 : ~halts (TM_from_str "1RB0RG_1LC1LD_0LD0LB_1RE0RC_1RF1RD_1RA0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_0RD0RB_1LE0LC_1LF1LD_1LA0LA_0RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5439_04 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LE0LD_1LC0LA_1LA0LF_0RB0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0RE0RD_1RC0RA_1RA0RF_0LB0LA_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5439_05 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD1RC_0RB0LE_0LF0LC_0RB1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD1LC_0LB0RE_0RF0RC_0LB1LA_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5439_06 : ~halts (TM_from_str "1RB0RG_1RC0LB_1RD1RG_1LE0RE_1RB0LF_---1LB_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_1LD1LG_1RE0LE_1LB0RF_---1RB_1LA0RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5439_07 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD1RA_1LF1LE_---0LF_1RA1LC_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RC_1RD1LA_1RF1RE_---0RF_1LA1RC_0RG1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5439_08 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD1LE_0RA0LE_---1LF_1LC0LA_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD1RE_0LA0RE_---1RF_1RC0RA_1RF1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5439_09 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD1LA_0LE1LE_1RC0LF_0RC1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD1RA_0RE1RE_1LC0RF_0LC1LF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5439_10 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD1RA_1LA0LE_0RE1LC_---0RA_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD1LA_1RA0RE_0LE1RC_---0LA_1RC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5439_11 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD1RA_1LA0LE_0RE1LC_---0RA_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD1LA_1RA0RE_0LE1RC_---0LA_1RE1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5439_12 : ~halts (TM_from_str "1RB1LA_0LC1RE_0RE1LD_1LC0LC_0RG1RF_1RB0RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LE_0LE1RD_1RC0RC_0LG1LF_1LB0LA_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5439_13 : ~halts (TM_from_str "1RB1LA_0RC0LD_1LA1RF_0LF1LE_1RC1LB_1RG1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RD_1RA1LF_0RF1RE_1LC1RB_1LG1LE_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5439_14 : ~halts (TM_from_str "1RB1LA_0RC0LG_1RD0RG_1RE1LD_1RF0RG_0LD---_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RG_1LD0LG_1LE1RD_1LF0LG_0RD---_1RG0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5439_15 : ~halts (TM_from_str "1RB1LA_0RC1LE_1RD1RC_0LD0LE_1LF0RG_---1LG_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1LD1LC_0RD0RE_1RF0LG_---1RG_0RA0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5439_16 : ~halts (TM_from_str "1RB1LA_1LC1LD_0RF0LD_1LE0RG_1LB0RB_0RA0RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RD_0LF0RD_1RE0LG_1RB0LB_0LA0LD_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5439_17 : ~halts (TM_from_str "1RB1LA_1RC0RG_1RD---_1LE0RC_1LF0LD_1RG0LE_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_1LD---_1RE0LC_1RF0RD_1LG0RE_0LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5439_18 : ~halts (TM_from_str "1RB1LA_1RC1RD_1LA0RF_1LG0LE_1RB1LD_0LE0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_1RA0LF_1RG0RE_1LB1RD_0RE0LB_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5439_19 : ~halts (TM_from_str "1RB1LB_1RC0LA_1LD1RF_0RF1RE_0RG0RC_1LA0RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1RD1LF_0LF1LE_0LG0LC_1RA0LD_---1RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5439_20 : ~halts (TM_from_str "1RB1LB_1RC0LC_1RD0LB_0RE1RG_1RF1RC_1LA1LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RC_1LD0RB_0LE1LG_1LF1LC_1RA1RB_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5439_21 : ~halts (TM_from_str "1RB1LB_1RC1LF_0RD1RE_0RE0LD_1LB0RC_1LG0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RF_0LD1LE_0LE0RD_1RB0LC_1RG0RD_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5439_22 : ~halts (TM_from_str "1RB1LC_0LC1RE_0LD1LD_1RB1LA_1LC1RF_---1RG_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LE_0RD1RD_1LB1RA_1RC1LF_---1LG_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5439_23 : ~halts (TM_from_str "1RB1LC_0RC0LG_1RD---_1LE0RF_0LB0LD_0RA1LA_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RG_1LD---_1RE0LF_0RB0RD_0LA1RA_0RE0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5439_24 : ~halts (TM_from_str "1RB1LC_0RC0LG_1RD---_1LE0RF_0LB0LD_0RA1RE_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RG_1LD---_1RE0LF_0RB0RD_0LA1LE_0RE0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
