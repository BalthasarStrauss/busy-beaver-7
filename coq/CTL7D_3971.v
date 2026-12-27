(* CTL7D_3971.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3971) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3971_00 : ~halts (TM_from_str "1RB1LG_0LC0RD_1RF1RD_1LE1LA_1LC0LE_0RE0RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LD_1LF1LD_1RE1RA_1RC0RE_0LE0LB_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3971_01 : ~halts (TM_from_str "1RB1LG_0LC1LD_1RE1LA_1LC0LD_---0RF_1LC1RF_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RD_1LE1RA_1RC0RD_---0LF_1RC1LF_1RC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3971_02 : ~halts (TM_from_str "1RB1LG_0LC1RD_1LF1LD_1LE0RB_1RF0LD_1LA0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LD_1RF1RD_1RE0LB_1LF0RD_1RA0LE_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3971_03 : ~halts (TM_from_str "1RB1LG_0RC0LC_1RD0LA_1LE0RG_0RG1LF_0LB1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RC_1LD0RA_1RE0LG_0LG1RF_0RB1RD_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3971_04 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LA0LE_1LE0RF_1LC1LD_1RE0LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LD_1RA0RE_1RE0LF_1RC1RD_1LE0RB_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3971_05 : ~halts (TM_from_str "1RB1LG_0RC0RD_1LA0LE_1RE1RF_1LC0LC_0RD0RC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LD_1RA0RE_1LE1LF_1RC0RC_0LD0LC_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3971_06 : ~halts (TM_from_str "1RB1LG_0RC1LC_1LD0RF_1LE1LA_1RC0LD_0RA0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RC_1RD0LF_1RE1RA_1LC0RD_0LA0RA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3971_07 : ~halts (TM_from_str "1RB1LG_0RC1LF_1RD0LG_1RE0RD_0LB0LC_1LE1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RF_1LD0RG_1LE0LD_0RB0RC_1RE1RA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3971_08 : ~halts (TM_from_str "1RB1LG_1LC0LB_1LD0LB_1RD0LE_1RA0RF_1RG---_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RB_1RD0RB_1LD0RE_1LA0LF_1LG---_1LE0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3971_09 : ~halts (TM_from_str "1RB1LG_1LC0RC_0RA0LD_1LE0LG_1LF0LB_1LB1LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_0LA0RD_1RE0RG_1RF0RB_1RB1RE_1LB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3971_10 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RA1LD_1LE1RB_0LC0LA_0LF0RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1LA1RD_1RE1LB_0RC0RA_0RF0LD_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3971_11 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RD0LC_0RE---_1LF1RE_0RC1LG_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1LD0RC_0LE---_1RF1LE_0LC1RG_0RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3971_12 : ~halts (TM_from_str "1RB1LG_1LC1LD_1RA0LD_0LE0RF_1RA0LA_1LB1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RD_1LA0RD_0RE0LF_1LA0RA_1RB1LA_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3971_13 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1LG_1RE1RB_1RF0RD_1LC0LF_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_0LD1RG_1LE1LB_1LF0LD_1RC0RF_1LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3971_14 : ~halts (TM_from_str "1RB1LG_1RC---_1RD0LG_1RE0RF_1LF1RB_1RD0LG_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_1LD0RG_1LE0LF_1RF1LB_1LD0RG_1RF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3971_15 : ~halts (TM_from_str "1RB1LG_1RC0LD_0LD0RB_1LB0LE_1RA1LF_1RB0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RD_0RD0LB_1RB0RE_1LA1RF_1LB0RA_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3971_16 : ~halts (TM_from_str "1RB1LG_1RC0LF_1LD1RA_---1LE_1LA0LB_0RB1RB_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RF_1RD1LA_---1RE_1RA0RB_0LB1LB_0RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3971_17 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD0LA_0LE1LB_1LF1LE_0RC---_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1LD0RA_0RE1RB_1RF1RE_0LC---_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3971_18 : ~halts (TM_from_str "1RB1LG_1RC0RE_1LD1RB_---1LB_1RG0LF_1LE0LA_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_1RD1LB_---1RB_1LG0RF_1RE0RA_0RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3971_19 : ~halts (TM_from_str "1RB1LG_1RC0RF_1RD0LG_1RE0RC_1LF1RB_---1LB_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1LD0RG_1LE0LC_1RF1LB_---1RB_1RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3971_20 : ~halts (TM_from_str "1RB1LG_1RC1LD_1LD0RF_1RF0LE_1LC0LF_1LA0RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RD_1RD0LF_1LF0RE_1RC0RF_1RA0LB_---1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3971_21 : ~halts (TM_from_str "1RB1LG_1RC1LF_1LD1RE_1RF0RC_1LE1RD_---1RG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RF_1RD1LE_1LF0LC_1RE1LD_---1LG_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3971_22 : ~halts (TM_from_str "1RB1LG_1RC1RB_0LD1RF_1RA0LE_1LA0LC_1LE0RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LB_0RD1LF_1LA0RE_1RA0RC_1RE0LD_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3971_23 : ~halts (TM_from_str "1RB1LG_1RC1RC_0RD0RE_1RE0RG_1RF1LA_0LE---_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LC_0LD0LE_1LE0LG_1LF1RA_0RE---_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3971_24 : ~halts (TM_from_str "1RB1LG_1RC1RC_1LD0LG_1LE1LD_1RF0LC_---0RA_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LC_1RD0RG_1RE1RD_1LF0RC_---0LA_1LF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
