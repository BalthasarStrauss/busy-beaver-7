(* CTL7D_3996.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3996) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3996_00 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LA1LD_1RE---_1LB0RF_0LE1RG_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RA1RD_1LE---_1RB0LF_0RE1LG_1RA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3996_01 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LE0LD_1RD0RB_1LG1LF_---0RG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RE0RD_1LD0LB_1RG1RF_---0LG_1RA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3996_02 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1LC_1RB0RE_0LF1LE_1RD1LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA1RC_1LB0LE_0RF1RE_1LD1RC_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3996_03 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RG1LA_0RF1RE_0RD---_1RA1RF_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1LG1RA_0LF1LE_0LD---_1LA1LF_0LB0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3996_04 : ~halts (TM_from_str "1RB0LG_1LC0RE_---1LD_1LA0LF_1RF1LE_0LC1RB_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_---1RD_1RA0RF_1LF1RE_0RC1LB_0LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3996_05 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LF1LD_1LA1LC_0RB1LA_0RC---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RF1RD_1RA1RC_0LB1RA_0LC---_1RD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3996_06 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LD0RC_0RE---_1LA1LE_0RB1LA_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RD0LC_0LE---_1RA1RE_0LB1RA_1RE0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3996_07 : ~halts (TM_from_str "1RB0LG_1LC1LA_---1LD_1RE0LD_0RF0LE_1LG1RF_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_---1RD_1LE0RD_0LF0RE_1RG1LF_0LD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3996_08 : ~halts (TM_from_str "1RB0LG_1LC1LC_1RG1LD_1RE0LA_0LB1RF_---0RC_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RC_1LG1RD_1LE0RA_0RB1LF_---0LC_1LB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3996_09 : ~halts (TM_from_str "1RB0LG_1LC1LG_1LD0LC_0RE0RB_---1RF_1RA0RE_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RG_1RD0RC_0LE0LB_---1LF_1LA0LE_1RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3996_10 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RG1LD_0LE0RE_1LF0LF_0LB---_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0LG1RD_0RE0LE_1RF0RF_0RB---_0LD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3996_11 : ~halts (TM_from_str "1RB0LG_1LC1RD_1RD0LB_0RE0RC_0LF0RB_1LA1LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1LD0RB_0LE0LC_0RF0LB_1RA1RF_1RF---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3996_12 : ~halts (TM_from_str "1RB0LG_1LC1RF_1RE0LD_1LC0LC_1RA0LB_0RG---_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_1LE0RD_1RC0RC_1LA0RB_0LG---_1RF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3996_13 : ~halts (TM_from_str "1RB0LG_1RC0LF_0LD1RD_0RG1RE_0RF---_1LF1RA_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RF_0RD1LD_0LG1LE_0LF---_1RF1LA_1LC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3996_14 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD1RF_1LE---_0LF1LA_1RA0RD_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD1LF_1RE---_0RF1RA_1LA0LD_1LF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3996_15 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RC_0LF1LE_1LB0LA_0RB0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LC_0RF1RE_1RB0RA_0LB0RD_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3996_16 : ~halts (TM_from_str "1RB0LG_1RC0RB_0LD0RA_0LE1RE_1LF---_1LA0LF_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LB_0RD0LA_0RE1LE_1RF---_1RA0RF_1RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3996_17 : ~halts (TM_from_str "1RB0LG_1RC0RC_1LD0RE_1LE0LD_1LF1LE_1RG0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LC_1RD0LE_1RE0RD_1RF1RE_1LG0RA_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3996_18 : ~halts (TM_from_str "1RB0LG_1RC0RE_0LD1LB_1LA1LC_1RF0LC_0RA0RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_0RD1RB_1RA1RC_1LF0RC_0LA0LF_0LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3996_19 : ~halts (TM_from_str "1RB0LG_1RC1LA_1LD0RF_---0RE_1RD1LB_1LF0RB_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RA_1RD0LF_---0LE_1LD1RB_1RF0LB_1LE1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3996_20 : ~halts (TM_from_str "1RB0LG_1RC1RC_0RD0RF_1LE0RG_1LF---_1LA1LA_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LC_0LD0LF_1RE0LG_1RF---_1RA1RA_1LE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3996_21 : ~halts (TM_from_str "1RB0RA_0LB1LC_1LD0LA_1RE0LC_1RF0RD_1LD0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RB1RC_1RD0RA_1LE0RC_1LF0LD_1RD0LG_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3996_22 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF0LD_1LE0RG_1RF---_1RA0RG_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF0RD_1RE0LG_1LF---_1LA0LG_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3996_23 : ~halts (TM_from_str "1RB0RA_0LC0LF_0RE1LD_1LB1LG_1LC1RA_---0LB_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RF_0LE1RD_1RB1RG_1RC1LA_---0RB_1RG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3996_24 : ~halts (TM_from_str "1RB0RA_0LC0LG_0RG1LD_0LE1LF_1RF---_1LF1LB_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RG_0LG1RD_0RE1RF_1LF---_1RF1RB_1LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
