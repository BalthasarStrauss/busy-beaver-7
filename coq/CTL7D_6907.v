(* CTL7D_6907.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6907) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6907_00 : ~halts (TM_from_str "1RB0RG_0RC1LF_1RD1LA_1RE0RA_0LF---_1LB0LB_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RF_1LD1RA_1LE0LA_0RF---_1RB0RB_0LF1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6907_01 : ~halts (TM_from_str "1RB0RG_1LC---_1LF1LD_0RE1RF_1RA0LF_1LE0RC_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1RF1RD_0LE1LF_1LA0RF_1RE0LC_1LD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6907_02 : ~halts (TM_from_str "1RB0RG_1LC---_1RA0LD_1RE0LF_0LF1RG_1LC1LE_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LA0RD_1LE0RF_0RF1LG_1RC1RE_0LD1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6907_03 : ~halts (TM_from_str "1RB0RG_1LC0RA_0LD0LB_0LE1LB_0RF---_1RG0LG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0RD0RB_0RE1RB_0LF---_1LG0RG_1LA0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6907_04 : ~halts (TM_from_str "1RB0RG_1LC0RC_1LD0RB_0LE1LF_1RA1LF_0RA0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1RD0LB_0RE1RF_1LA1RF_0LA0RG_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6907_05 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LD1RD_0LE0RB_1RA0LD_0RA1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_0RD1LD_0RE0LB_1LA0RD_0LA1LF_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6907_06 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RF1LD_0LE1LD_1LA0LG_1RA---_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LF1RD_0RE1RD_1RA0RG_1LA---_1LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6907_07 : ~halts (TM_from_str "1RB0RG_1LC1LA_---0LD_1LE1LD_1RF1LB_1RA1RF_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RA_---0RD_1RE1RD_1LF1RB_1LA1LF_1LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6907_08 : ~halts (TM_from_str "1RB0RG_1LC1LB_0RD0LB_1RE1RD_1LB0RF_0RE0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_0LD0RB_1LE1LD_1RB0LF_0LE0LA_---0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6907_09 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RA0LD_0LC0LE_0LF1LD_1LD1RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_1LA0RD_0RC0RE_0RF1RD_1RD1LC_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6907_10 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LE1LA_1LD0RB_---1LF_1RG0LA_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_0RE1RA_1RD0LB_---1RF_1LG0RA_0RF0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6907_11 : ~halts (TM_from_str "1RB0RG_1LC1RD_1LC1LD_1RE1RF_1RC0LB_---0RA_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_1RC1RD_1LE1LF_1LC0RB_---0LA_0LC0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6907_12 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LD0LB_1LA0LB_0RF1RD_1RD0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_0RD0RB_1RA0RB_0LF1LD_1LD0LA_---0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6907_13 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD0LB_1RC1LE_1RF1RC_1RA0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1RD0RB_1LC1RE_1LF1LC_1LA0LE_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6907_14 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD1RE_1LG0LC_1LF---_0LD1RA_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD1LE_1RG0RC_1RF---_0RD1LA_1LD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6907_15 : ~halts (TM_from_str "1RB0RG_1RC0LF_0LD0LB_1LE1LD_1RF0LC_0RA1RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_0RD0RB_1RE1RD_1LF0RC_0LA1LF_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6907_16 : ~halts (TM_from_str "1RB0RG_1RC0LG_1RD0RE_1RE---_1LF0RB_1LB0LA_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RG_1LD0LE_1LE---_1RF0LB_1RB0RA_1RE1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6907_17 : ~halts (TM_from_str "1RB0RG_1RC0RA_0LD0LB_1LE1LD_1RF0LC_0RA1RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_0RD0RB_1RE1RD_1LF0RC_0LA1LF_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6907_18 : ~halts (TM_from_str "1RB0RG_1RC0RB_1RD1LC_1LE0RE_1RF0LC_0LG1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LB_1LD1RC_1RE0LE_1LF0RC_0RG1LA_---1LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6907_19 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD---_1RE1RD_1LF0RA_1LE0LB_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LC_1RD---_1LE1LD_1RF0LA_1RE0RB_0LF0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6907_20 : ~halts (TM_from_str "1RB0RG_1RC0RE_1RD0LC_1LE1RD_1RA1LF_0RG1LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_1LD0RC_1RE1LD_1LA1RF_0LG1RC_---1LB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6907_21 : ~halts (TM_from_str "1RB0RG_1RC1RC_1RD1RF_1RE0LB_1LE1LC_---0RA_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LC_1LD1LF_1LE0RB_1RE1RC_---0LA_0LE0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6907_22 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1LE_0RG0RC_1LF0RC_1LD0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD1RE_0LG0LC_1RF0LC_1RD0RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6907_23 : ~halts (TM_from_str "1RB1LA_0LA0LC_---1RD_0RE1RD_0RF0LB_1LF1LG_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0RC_---1LD_0LE1LD_0LF0RB_1RF1RG_1LC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6907_24 : ~halts (TM_from_str "1RB1LA_0RC0LB_1RD0RF_1RE0RB_1LA1RC_1RG0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RB_1LD0LF_1LE0LB_1RA1LC_1LG0RC_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
