(* CTL7D_884.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 884) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_884_00 : ~halts (TM_from_str "1RB1LB_0LC1LG_1RD1LC_---0RE_1RF1LC_1LA1RF_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RG_1LD1RC_---0LE_1LF1RC_1RA1LF_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_884_01 : ~halts (TM_from_str "1RB1LB_0LC1RD_0LD1LC_1RE0LA_1LF---_0RG1RF_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LD_0RD1RC_1LE0RA_1RF---_0LG1LF_1LA0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_884_02 : ~halts (TM_from_str "1RB1LB_0LC1RD_0LD1LC_1RE0LA_1RF---_0RG0LG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LD_0RD1RC_1LE0RA_1LF---_0LG0RG_1LA0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_884_03 : ~halts (TM_from_str "1RB1LB_0LC1RD_0LF0RD_0RE1RF_1LC1RA_0RG0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LD_0RF0LD_0LE1LF_1RC1LA_0LG0RE_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_884_04 : ~halts (TM_from_str "1RB1LB_0LC1RD_0RD1LA_1RE1LF_1LC0RC_---0LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LD_0LD1RA_1LE1RF_1RC0LC_---0RG_1LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_884_05 : ~halts (TM_from_str "1RB1LB_0LC1RD_1LD1LA_1RE0LF_0RB0RA_---1LG_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LD_1RD1RA_1LE0RF_0LB0LA_---1RG_0RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_884_06 : ~halts (TM_from_str "1RB1LB_0LC1RE_0LD1LC_1RA1LA_1RD0RF_0RG1RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LE_0RD1RC_1LA1RA_1LD0LF_0LG1LB_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_884_07 : ~halts (TM_from_str "1RB1LB_0LC1RE_1RA1LD_1LC0LF_1LC0RB_0LG0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LE_1LA1RD_1RC0RF_1RC0LB_0RG0RA_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_884_08 : ~halts (TM_from_str "1RB1LB_0LC1RE_1RA1LD_1LC0LF_1LC0RB_1LG0LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LE_1LA1RD_1RC0RF_1RC0LB_1RG0RA_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_884_09 : ~halts (TM_from_str "1RB1LB_0LC1RE_1RB1LD_1LC0RA_0RF1RA_---1RG_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LE_1LB1RD_1RC0LA_0LF1LA_---1LG_0LC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_884_10 : ~halts (TM_from_str "1RB1LB_0LC1RF_0RA1LD_1LE0LA_1LC0RB_0RG1RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LF_0LA1RD_1RE0RA_1RC0LB_0LG1LE_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_884_11 : ~halts (TM_from_str "1RB1LB_0LC1RF_0RA1LD_1LE0LA_1LC0RB_1RG1RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LF_0LA1RD_1RE0RA_1RC0LB_1LG1LE_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_884_12 : ~halts (TM_from_str "1RB1LB_0LC1RF_1LA0RD_1RE---_1RF0LA_1RC1RG_0RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LF_1RA0LD_1LE---_1LF0RA_1LC1LG_0LF1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_884_13 : ~halts (TM_from_str "1RB1LB_0LC1RF_1LE0RD_1LC1LE_1LA0LD_---0RG_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LF_1RE0LD_1RC1RE_1RA0RD_---0LG_1LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_884_14 : ~halts (TM_from_str "1RB1LB_0LC1RG_1LE0RD_1LC1LG_0RF0LD_---1RA_0RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1LG_1RE0LD_1RC1RG_0LF0RD_---1LA_0LE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_884_15 : ~halts (TM_from_str "1RB1LB_0RC---_0RD1RD_0RE0LG_1RF1LB_1LD1LE_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC---_0LD1LD_0LE0RG_1LF1RB_1RD1RE_1RF0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_884_16 : ~halts (TM_from_str "1RB1LB_0RC---_0RD1RD_0RE0LG_1RF1RD_1LD1LE_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC---_0LD1LD_0LE0RG_1LF1LD_1RD1RE_1RF0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_884_17 : ~halts (TM_from_str "1RB1LB_0RC---_1RD0LA_1LE0RF_0LA0LD_1LD0RG_0RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC---_1LD0RA_1RE0LF_0RA0RD_1RD0LG_0LC1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_884_18 : ~halts (TM_from_str "1RB1LB_0RC---_1RD0LA_1LE0RF_1LB0LD_1LD0RG_0RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC---_1LD0RA_1RE0LF_1RB0RD_1RD0LG_0LC1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_884_19 : ~halts (TM_from_str "1RB1LB_0RC---_1RD0LA_1LE0RG_1LF0LD_0RC1RC_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC---_1LD0RA_1RE0LG_1RF0RD_0LC1LC_1RD0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_884_20 : ~halts (TM_from_str "1RB1LB_0RC---_1RD0LE_0LD0RE_1RF0LA_1LG0RE_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC---_1LD0RE_0RD0LE_1LF0RA_1RG0LE_1RC0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_884_21 : ~halts (TM_from_str "1RB1LB_0RC---_1RD1LG_1RE0LF_1LE1LF_0LA0RD_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC---_1LD1RG_1LE0RF_1RE1RF_0RA0LD_1RC1RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_884_22 : ~halts (TM_from_str "1RB1LB_0RC0LA_0LD0LG_1RE1LG_1LF1LD_---0LC_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_0RD0RG_1LE1RG_1RF1RD_---0RC_1LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_884_23 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LC---_1RA1LF_---1LG_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RC---_1LA1RF_---1RG_0RA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_884_24 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD0LE_0LC---_1RA1LF_---1LG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD0RE_0RC---_1LA1RF_---1RG_0LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
