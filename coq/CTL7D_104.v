(* CTL7D_104.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 104) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_104_00 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LB---_1LE0LB_1RF0LD_1RA1LG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_0RB---_1RE0RB_1LF0RD_1LA1RG_0LE1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_104_01 : ~halts (TM_from_str "1RB0RE_1RC1LD_0LB0RE_0LA0LB_1LF1RE_0RB0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_0RB0LE_0RA0RB_1RF1LE_0LB0RG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_104_02 : ~halts (TM_from_str "1RB0RE_1RC1LD_1LB1RA_1RE1LB_0RC1RF_1LG0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RD_1RB1LA_1LE1RB_0LC1LF_1RG0RB_---0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_104_03 : ~halts (TM_from_str "1RB0RE_1RC1LF_1RD0RG_0LE1LD_1LA1LD_---1LB_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RF_1LD0LG_0RE1RD_1RA1RD_---1RB_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_104_04 : ~halts (TM_from_str "1RB0RE_1RC1RA_1LD0RB_---1LC_0LF0LG_1LG0RA_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LA_1RD0LB_---1RC_0RF0RG_1RG0LA_1RB0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_104_05 : ~halts (TM_from_str "1RB0RE_1RC1RA_1LD0RD_0RB1LE_1RF0LD_1RG0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LA_1RD0LD_0LB1RE_1LF0RD_1LG0RF_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_104_06 : ~halts (TM_from_str "1RB0RF_0LB0LC_1LD1LB_0LE0LG_1RE0RF_1LD1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB0RC_1RD1RB_0RE0RG_1LE0LF_1RD1LF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_104_07 : ~halts (TM_from_str "1RB0RF_0LC0LB_0RE1LD_1LB0RD_1RE1RF_1LB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RB_0LE1RD_1RB0LD_1LE1LF_1RB0LG_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_104_08 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RA1LD_0LC1RE_1RC1LC_1RG1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_1LA1RD_0RC1LE_1LC1RC_1LG1RF_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_104_09 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RA1LD_0LC1RE_1RD1LC_1RG1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_1LA1RD_0RC1LE_1LD1RC_1LG1RF_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_104_10 : ~halts (TM_from_str "1RB0RF_0LC0RE_0RA1LD_0LC0LG_0LE1LC_1RA0LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LE_0LA1RD_0RC0RG_0RE1RC_1LA0RD_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_104_11 : ~halts (TM_from_str "1RB0RF_0LC0RF_0LD1LC_1RD1RE_1RF0RA_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LF_0RD1RC_1LD1LE_1LF0LA_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_104_12 : ~halts (TM_from_str "1RB0RF_0LC0RF_0LD1LC_1RD1RE_1RF0RB_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LF_0RD1RC_1LD1LE_1LF0LB_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_104_13 : ~halts (TM_from_str "1RB0RF_0LC1LC_1RD0LB_0LE0LG_1RE0RF_1LD1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RC_1LD0RB_0RE0RG_1LE0LF_1RD1LF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_104_14 : ~halts (TM_from_str "1RB0RF_0LC1LG_1RD1LC_1RF0RE_0RC0RB_1RA0LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RG_1LD1RC_1LF0LE_0LC0LB_1LA0RC_1RB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_104_15 : ~halts (TM_from_str "1RB0RF_0LC1RA_1RE0LD_1LC1LD_---0LB_0RG1RF_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LA_1LE0RD_1RC1RD_---0RB_0LG1LF_1RB1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_104_16 : ~halts (TM_from_str "1RB0RF_0LC1RC_1LE1LD_0LE---_0RF0LC_1LG1RE_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LC_1RE1RD_0RE---_0LF0RC_1RG1LE_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_104_17 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RD0LB_1LE0LG_---1LA_1LC1RA_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LC_1LD0RB_1RE0RG_---1RA_1RC1LA_1RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_104_18 : ~halts (TM_from_str "1RB0RF_0LC1RD_0LF1LD_1LE0LD_1RA0RC_1RG0RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LD_0RF1RD_1RE0RD_1LA0LC_1LG0LB_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_104_19 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1LB_0RB0LB_0RA0RG_1LD---_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_1RD1RB_0LB0RB_0LA0LG_1RD---_1RB1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_104_20 : ~halts (TM_from_str "1RB0RF_0LC1RF_0LD1LC_1RE0LC_0RA0LD_1RG0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LF_0RD1RC_1LE0RC_0LA0RD_1LG0RE_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_104_21 : ~halts (TM_from_str "1RB0RF_0RC---_0LD0RE_1RE1LD_0RF1RG_1LC0LA_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_0RD0LE_1LE1RD_0LF1LG_1RC0RA_1LA0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_104_22 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1LF_0LE0RC_1RE0LF_1LC0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD1RF_0RE0LC_1LE0RF_1RC0LG_1LF1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_104_23 : ~halts (TM_from_str "1RB0RF_0RC0LA_1RD0LE_1RE0LF_1LC1LB_1RA1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RA_1LD0RE_1LE0RF_1RC1RB_1LA1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_104_24 : ~halts (TM_from_str "1RB0RF_0RC0LA_1RD0LE_1RE1RB_1LC1LB_1RG---_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RA_1LD0RE_1LE1LB_1RC1RB_1LG---_1LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
