(* CTL7D_5393.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5393) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5393_00 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD0RE_---1LE_0LA1RA_1LA1LF_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD0LE_---1RE_0RA1LA_1RA1RF_0LC1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5393_01 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD1RB_0RE---_1LE1LA_0LA1LF_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD1LB_0LE---_1RE1RA_0RA1RF_1RE1LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5393_02 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD1RG_1RE1RF_1LE1LA_1RC0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RD_0LD1LG_1LE1LF_1RE1RA_1LC0RA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5393_03 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD0RB_1RE0LG_1LA1LF_0LE0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0LD0LB_1LE0RG_1RA1RF_0RE0LB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5393_04 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RE_0LA1LD_1LA1RE_---1LD_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD0LE_0RA1RD_1RA1LE_---1RD_0LC0LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5393_05 : ~halts (TM_from_str "1RB0LF_1RC1RG_1LD0RE_0RF1LE_0LD0LC_0RA1RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1RD0LE_0LF1RE_0RD0RC_0LA1LD_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5393_06 : ~halts (TM_from_str "1RB0LG_0RC0RA_1RD1LC_1RE0RB_1RF---_1LG0RE_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1LD1RC_1LE0LB_1LF---_1RG0LE_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5393_07 : ~halts (TM_from_str "1RB0LG_1LB1RC_1RE0RD_1LA0RG_0LF0RF_---1RD_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB1LC_1LE0LD_1RA0LG_0RF0LF_---1LD_0RA1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5393_08 : ~halts (TM_from_str "1RB0LG_1LC1LD_1RE0LD_0LB0RE_1RF1RA_0RA0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RD_1LE0RD_0RB0LE_1LF1LA_0LA0LE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5393_09 : ~halts (TM_from_str "1RB0LG_1LC1RC_1LF1RD_0RB1LE_0RE0LC_1LA0LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LC_1RF1LD_0LB1RE_0LE0RC_1RA0RA_1RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5393_10 : ~halts (TM_from_str "1RB0LG_1LC1RD_1LE0RB_0RC1RB_1LF1RA_1LA0LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1RE0LB_0LC1LB_1RF1LA_1RA0RC_---0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5393_11 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LE0LD_1LC0LA_1LA0LF_0RB0RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0RE0RD_1RC0RA_1RA0RF_0LB0LA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5393_12 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RB_0LE0LC_1LF1RE_1RB0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LB_0RE0RC_1RF1LE_1LB0RD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5393_13 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RF_1LE1LD_0LA1RB_1LC0RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LF_1RE1RD_0RA1LB_1RC0LC_0RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5393_14 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RA_1LA1LE_---0LF_0RD0LD_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LA_1RA1RE_---0RF_0LD0RD_1RB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5393_15 : ~halts (TM_from_str "1RB0RA_0LC1LF_0RE1LD_0LC0LB_1RA1RG_---1LE_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RF_0LE1RD_0RC0RB_1LA1LG_---1RE_1LG0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5393_16 : ~halts (TM_from_str "1RB0RA_1RC0RB_0LD1LG_1LF1LE_0RE1LC_0RG0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LB_0RD1RG_1RF1RE_0LE1RC_0LG0RB_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5393_17 : ~halts (TM_from_str "1RB0RB_0LB1RC_1RD1RC_1LE1RA_1LG1LF_---0LG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RB1LC_1LD1LC_1RE1LA_1RG1RF_---0RG_1LA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5393_18 : ~halts (TM_from_str "1RB0RB_0LC1RB_1RD1RC_1LE1RA_1LG1LF_---0LG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LB_1LD1LC_1RE1LA_1RG1RF_---0RG_1LA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5393_19 : ~halts (TM_from_str "1RB0RB_0RC0RG_1RD---_1LE1LD_1RG0LF_0RC0LB_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LG_1LD---_1RE1RD_1LG0RF_0LC0RB_0RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5393_20 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RA0LD_1LE0LF_0RF0LA_0LB1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_1LA0RD_1RE0RF_0LF0RA_0RB1RG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5393_21 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RA0LD_1LE0LG_1LF0LA_0RD0RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_1LA0RD_1RE0RG_1RF0RA_0LD0LC_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5393_22 : ~halts (TM_from_str "1RB0RB_1LC0RD_1LF1LD_1LE0LB_1LC0LC_0RG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LD_1RF1RD_1RE0RB_1RC0RC_0LG---_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5393_23 : ~halts (TM_from_str "1RB0RB_1LC1LE_0LD1RA_1RB1LC_1RF0RG_1RB1RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_0RD1LA_1LB1RC_1LF0LG_1LB1LE_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5393_24 : ~halts (TM_from_str "1RB0RB_1LC1LE_0LD1RA_1RE1LC_1RF0RG_0LC1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_0RD1LA_1LE1RC_1LF0LG_0RC1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
