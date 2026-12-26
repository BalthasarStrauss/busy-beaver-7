(* CTL7D_1455.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1455) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1455_00 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LD1LC_1RE1RF_1RA---_1RD0LF_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_0RD1RC_1LE1LF_1LA---_1LD0RF_0LB1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1455_01 : ~halts (TM_from_str "1RB0RD_1LC1LG_1LA1RA_1RE0LE_0RF1LG_1LC1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_1RA1LA_1LE0RE_0LF1RG_1RC1LE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1455_02 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD0LC_1LE0RF_1RA0LF_0LE0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_0RD0RC_1RE0LF_1LA0RF_0RE0LC_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1455_03 : ~halts (TM_from_str "1RB0RD_1LC1RG_0LD1LB_1RE0LF_1RF0RF_1LB0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_0RD1RB_1LE0RF_1LF0LF_1RB0LA_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1455_04 : ~halts (TM_from_str "1RB0RD_1RC0LA_1LB0RF_1LE1RG_0LB1LG_0RD0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RA_1RB0LF_1RE1LG_0RB1RG_0LD0LE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1455_05 : ~halts (TM_from_str "1RB0RD_1RC0LF_0LA1LE_1RE---_1LF1RG_1LB0LE_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_0RA1RE_1LE---_1RF1LG_1RB0RE_0LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1455_06 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LD1RA_1RE0LD_0LF0RB_1LD1LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RG_1RD1LA_1LE0RD_0RF0LB_1RD1RF_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1455_07 : ~halts (TM_from_str "1RB0RD_1RC0RG_0LA---_1RE0LE_1RF1LB_1LG0LA_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_0RA---_1LE0RE_1LF1RB_1RG0RA_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1455_08 : ~halts (TM_from_str "1RB0RD_1RC1LG_1LD0RD_1RE1LC_---0RF_1RG1LA_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RG_1RD0LD_1LE1RC_---0LF_1LG1RA_0LA0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1455_09 : ~halts (TM_from_str "1RB0RD_1RC1LG_1RD1RA_1LE1RA_0LF0LA_1LB0LE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RG_1LD1LA_1RE1LA_0RF0RA_1RB0RE_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1455_10 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LA0RG_1LB1LE_0LF1LE_0RA1LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_1RA0LG_1RB1RE_0RF1RE_0LA1RE_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1455_11 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD0RF_1RA0LE_1LD0LD_1RG---_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD0LF_1LA0RE_1RD0RD_1LG---_1RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1455_12 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD1RF_1RA0LE_1LD0LD_0RG---_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD1LF_1LA0RE_1RD0RD_0LG---_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1455_13 : ~halts (TM_from_str "1RB0RE_0LB0RC_1LD0LA_0LE1LD_1RF0LF_1RC1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RB0LC_1RD0RA_0RE1RD_1LF0RF_1LC1RG_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1455_14 : ~halts (TM_from_str "1RB0RE_0LC---_0RA0RD_1LE1LC_0LF1LE_1RG0LG_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC---_0LA0LD_1RE1RC_0RF1RE_1LG0RG_1LD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1455_15 : ~halts (TM_from_str "1RB0RE_0LC---_1LE0LD_0LB0RF_0LF1LE_1RG0LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC---_1RE0RD_0RB0LF_0RF1RE_1LG0RG_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1455_16 : ~halts (TM_from_str "1RB0RE_0LC0LD_1LD0RB_1RA1LB_1RF---_1RA1RG_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RD_1RD0LB_1LA1RB_1LF---_1LA1LG_1LF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1455_17 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1LD_1LE0LC_1RA0LD_1RG---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1RD_1RE0RC_1LA0RD_1LG---_1LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1455_18 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA0LB_0RD1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA0RB_0LD1LG_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1455_19 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA0LG_0RD1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA0RG_0LD1LG_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1455_20 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA0RF_0RD0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA0LF_0LD0RG_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1455_21 : ~halts (TM_from_str "1RB0RE_0LC1LD_1LA0RC_---0LE_1RF0LF_0RG1LD_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RD_1RA0LC_---0RE_1LF0RF_0LG1RD_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1455_22 : ~halts (TM_from_str "1RB0RE_0LC1RE_0RF1RD_1LA1RC_1LE0LB_1RG0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LE_0LF1LD_1RA1LC_1RE0RB_1LG0RE_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1455_23 : ~halts (TM_from_str "1RB0RE_0LC1RF_1RA1LD_0LE1LC_1LA1LD_1RG0RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LF_1LA1RD_0RE1RC_1RA1RD_1LG0LB_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1455_24 : ~halts (TM_from_str "1RB0RE_0RC---_1LD0RG_1LE0LF_1RA0LD_0LG0LD_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1RD0LG_1RE0RF_1LA0RD_0RG0RD_0RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
