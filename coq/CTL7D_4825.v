(* CTL7D_4825.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4825) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4825_00 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD0LA_1RB1RD_0RG0RF_1LA1RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD0RA_1LB1LD_0LG0LF_1RA1LF_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4825_01 : ~halts (TM_from_str "1RB1LC_1LA1RE_1RD1LC_0RF1LE_1LG0LC_0RB0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1LD1RC_0LF1RE_1RG0RC_0LB0RC_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4825_02 : ~halts (TM_from_str "1RB1LC_1LA1RF_1RD0LA_---0RE_1RG0RB_1RB0LC_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_1LD0RA_---0LE_1LG0LB_1LB0RC_0LB1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4825_03 : ~halts (TM_from_str "1RB1LC_1LB0LC_0LD1RE_1LA0LF_1RA0RA_1LG0LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB0RC_0RD1LE_1RA0RF_1LA0LA_1RG0RA_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4825_04 : ~halts (TM_from_str "1RB1LC_1LC0LA_1LD1LB_1RE0LD_1RF1RE_0LA0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RA_1RD1RB_1LE0RD_1LF1LE_0RA0LG_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4825_05 : ~halts (TM_from_str "1RB1LC_1LC0LC_1RD1LB_0LE0RE_0RF0RA_0LG---_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RC_1LD1RB_0RE0LE_0LF0LA_0RG---_0RF0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4825_06 : ~halts (TM_from_str "1RB1LC_1LC0LG_1RE1LD_0LE---_0RB0RF_1LG0RA_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RG_1LE1RD_0RE---_0LB0LF_1RG0LA_1RB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4825_07 : ~halts (TM_from_str "1RB1LC_1LC0RE_1RB1LD_1LC0LG_0RF0RA_1RC0RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_1LB1RD_1RC0RG_0LF0LA_1LC0LD_0RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4825_08 : ~halts (TM_from_str "1RB1LC_1LC1RF_1LA1RD_0RG0LE_---0LC_1RA0RE_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LF_1RA1LD_0LG0RE_---0RC_1LA0LE_1LC0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4825_09 : ~halts (TM_from_str "1RB1LC_1LC1RG_0RD0LB_---1RE_1RF0LE_0RA1RF_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LG_0LD0RB_---1LE_1LF0RE_0LA1LF_1RA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4825_10 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0RF_1LE0RG_1LF0LF_1RC0LE_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1LD0LF_1RE0LG_1RF0RF_1LC0RE_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4825_11 : ~halts (TM_from_str "1RB1LC_1RC0LE_1RD0RB_1LE0RF_1LB0LB_1RA1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RE_1LD0LB_1RE0LF_1RB0RB_1LA1LG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4825_12 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LD0RE_0LG1LA_1LF1RE_1LB0RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB1LC_1RD0LE_0RG1RA_1RF1LE_1RB0LF_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4825_13 : ~halts (TM_from_str "1RB1LD_0LC0LB_1RE0LD_1LB0RE_1RF1RG_0LA1RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0RB_1LE0RD_1RB0LE_1LF1LG_0RA1LE_0LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4825_14 : ~halts (TM_from_str "1RB1LD_0LC0RC_---0RD_1RE0LG_0LF0RC_1LG1LF_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_---0LD_1LE0RG_0RF0LC_1RG1RF_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4825_15 : ~halts (TM_from_str "1RB1LD_0LC1LB_1RC1LA_1LG0RE_1RF1LE_---1RD_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RB_1LC1RA_1RG0LE_1LF1RE_---1LD_0LC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4825_16 : ~halts (TM_from_str "1RB1LD_0LC1RB_1RA1LC_1LA1RE_0RD1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LB_1LA1RC_1RA1LE_0LD1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4825_17 : ~halts (TM_from_str "1RB1LD_0LC1RF_0LD1LC_1RE0LA_1LA0RA_1RG---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LF_0RD1RC_1LE0RA_1RA0LA_1LG---_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4825_18 : ~halts (TM_from_str "1RB1LD_0LC1RF_1RE1LD_0LE0LG_0RB0LE_1LA1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LF_1LE1RD_0RE0RG_0LB0RE_1RA1LA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4825_19 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LD1RE_1LB0LF_1RC0RC_---1LG_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RD_1RD1LE_1RB0RF_1LC0LC_---1RG_1LC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4825_20 : ~halts (TM_from_str "1RB1LD_0RC0RB_1LC0LA_1LE0LA_1RF1LD_---0RG_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LB_1RC0RA_1RE0RA_1LF1RD_---0LG_0LB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4825_21 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LC0LA_1LA0LA_0RF1RA_---0RG_0RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_1RC0RA_1RA0RA_0LF1LA_---0LG_0LD0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4825_22 : ~halts (TM_from_str "1RB1LD_0RC1RE_0RD1RC_1LE1LF_1LF1RG_1LA0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_0LD1LC_1RE1RF_1RF1LG_1RA0RA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4825_23 : ~halts (TM_from_str "1RB1LD_1LC---_1RE0LD_1RC0LA_1RG0RF_1RC1RB_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_1LE0RD_1LC0RA_1LG0LF_1LC1LB_1RD1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4825_24 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LA1RC_1LA0LA_0RF1RA_1RG0RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RA1LC_1RA0RA_0LF1LA_1LG0LF_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
