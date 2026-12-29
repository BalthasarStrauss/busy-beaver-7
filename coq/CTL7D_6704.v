(* CTL7D_6704.v — 16 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6704) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6704_00 : ~halts (TM_from_str "1RB1RA_1LC1RE_0LD0LB_1RA1LG_0RF---_1RC0RA_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0RD0RB_1LA1RG_0LF---_1LC0LA_0RC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6704_01 : ~halts (TM_from_str "1RB1RB_1RC1RF_0RD0RA_1LE0LD_1LF0RA_0RG1RD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LF_0LD0LA_1RE0RD_1RF0LA_0LG1LD_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6704_02 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RA_0LE1RG_0RF1LE_0RA1LD_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LA_0RE1LG_0LF1RE_0LA1RD_0LA1LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6704_03 : ~halts (TM_from_str "1RB1RC_0RC0RB_0LD0RF_0LA1LE_1LD---_1LA0LG_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LB_0RD0LF_0RA1RE_1RD---_1RA0RG_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6704_04 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RE0LD_0LE0RD_1LF0RG_1LA0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_0LE0RD_0RE0LD_1RF0LG_1RA0RF_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6704_05 : ~halts (TM_from_str "1RB1RD_1LC1LB_1LD0LB_0RE0LA_0RF0RA_---1LG_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1RD0RB_0LE0RA_0LF0LA_---1RG_1LG0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6704_06 : ~halts (TM_from_str "1RB1RE_0LC1RF_1RE0LD_1LB---_0RA0RG_0LG1LF_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LF_1LE0RD_1RB---_0LA0LG_0RG1RF_0RC0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6704_07 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LA0LD_0LB0RE_0RA1RF_0LG0LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RA0RD_0RB0LE_0LA1LF_0RG0RF_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6704_08 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LA0LC_0RA---_1RF1LG_1RB1LG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RA0RC_0LA---_1LF1RG_1LB1RG_0LC0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6704_09 : ~halts (TM_from_str "1RB1RE_1LC1RG_0LE0LD_1LC0LC_1RC1RF_0RG---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_0RE0RD_1RC0RC_1LC1LF_0LG---_1LA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6704_10 : ~halts (TM_from_str "1RB1RF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_0LF1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_0RF1RG_---0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6704_11 : ~halts (TM_from_str "1RB1RF_1LC0LC_0RD0LB_1LE1RE_1LB0RA_0RB0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_0LD0RB_1RE1LE_1RB0LA_0LB0LG_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6704_12 : ~halts (TM_from_str "1RB1RF_1LC1RG_---1LD_1LE0LB_1RF1RG_0RA1RB_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_---1RD_1RE0RB_1LF1LG_0LA1LB_1RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6704_13 : ~halts (TM_from_str "1RB1RG_0LC0RG_1LE0LD_1LC---_0LF1RF_1RG0LB_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LG_1RE0RD_1RC---_0RF1LF_1LG0RB_0LA0LB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6704_14 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD1RD_1LB0RA_1LF0LC_0RA0LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD1LD_1RB0LA_1RF0RC_0LA0RB_0RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6704_15 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RE0RD_0LB0LE_1LD1RF_0RA0RC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1LE0LD_0RB0RE_1RD1LF_0LA0LC_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
