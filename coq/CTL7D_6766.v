(* CTL7D_6766.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6766) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6766_00 : ~halts (TM_from_str "1RB0LA_1LC0RF_0RE1LD_1LE---_1LA0RB_1LG0RE_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0LE1RD_1RE---_1RA0LB_1RG0LE_0RG1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6766_01 : ~halts (TM_from_str "1RB0LA_1LC0RG_1RG0LD_1RE---_0RE1RF_1LF0LC_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_1LG0RD_1LE---_0LE1LF_1RF0RC_0RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6766_02 : ~halts (TM_from_str "1RB0LA_1LC1LD_1LA0LD_0LE0RG_1RF---_0RF1RG_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RD_1RA0RD_0RE0LG_1LF---_0LF1LG_1RG0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6766_03 : ~halts (TM_from_str "1RB0LA_1LC1LD_1LA0LD_1RE0RF_0RE1RF_1LG0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RD_1RA0RD_1LE0LF_0LE1LF_1RG0RC_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6766_04 : ~halts (TM_from_str "1RB0LA_1LC1LD_1LG0LD_1RE---_0RF0LC_0LG0RB_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RD_1RG0RD_1LE---_0LF0RC_0RG0LB_0LE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6766_05 : ~halts (TM_from_str "1RB0LA_1LC1LF_0LE0RD_1RE0RB_1LA1RG_0RF1RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RF_0RE0LD_1LE0LB_1RA1LG_0LF1LC_1LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6766_06 : ~halts (TM_from_str "1RB0LA_1LC1RB_---1LD_0RE1LA_1RG1RF_1RA0RE_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LB_---1RD_0LE1RA_1LG1LF_1LA0LE_1LF0LC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6766_07 : ~halts (TM_from_str "1RB0LA_1LC1RE_0LE0RD_0RA0RB_1LF0RF_1LA1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_0RE0LD_0LA0LB_1RF0LF_1RA1LG_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6766_08 : ~halts (TM_from_str "1RB0LA_1LC1RE_0LF1LD_1RB---_1LE0RB_1LA0LG_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_0RF1RD_1LB---_1RE0LB_1RA0RG_1LC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6766_09 : ~halts (TM_from_str "1RB0LA_1RC0RB_1RD0LD_1LE0RE_1RA0LF_0LG0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LB_1LD0RD_1RE0LE_1LA0RF_0RG0RD_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6766_10 : ~halts (TM_from_str "1RB0LA_1RC1LD_1LB0LE_1LF0RC_0LF1LA_1RG---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RD_1RB0RE_1RF0LC_0RF1RA_1LG---_0LG1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6766_11 : ~halts (TM_from_str "1RB0LA_1RC1RE_1LD1LA_0LG0LC_1RF0RD_1RA0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LE_1RD1RA_0RG0RC_1LF0LD_1LA0LE_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6766_12 : ~halts (TM_from_str "1RB0LA_1RC1RE_1RD1RA_0LE0RF_1LA0LB_0RG---_0RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LE_1LD1LA_0RE0LF_1RA0RB_0LG---_0LC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6766_13 : ~halts (TM_from_str "1RB0LB_0LC0RC_0LF1LD_0LE0LG_1RA0RF_0RE---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LC_0RF1RD_0RE0RG_1LA0LF_0LE---_0RA0RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6766_14 : ~halts (TM_from_str "1RB0LB_0LC0RE_1LG1LD_0LE0LF_1RA1RC_0LA0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_1RG1RD_0RE0RF_1LA1LC_0RA0RF_---0LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6766_15 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RD1LA_0RE---_1LC0RF_1RE1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RB_1LD1RA_0LE---_1RC0LF_1LE1LG_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6766_16 : ~halts (TM_from_str "1RB0LB_0LC1LF_1LA0RD_1RE0LG_0RC1RD_1RC0LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RF_1RA0LD_1LE0RG_0LC1LD_1LC0RA_0RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6766_17 : ~halts (TM_from_str "1RB0LB_0LC1LF_1LA0RD_1RE0LG_0RC1RD_1RC0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RF_1RA0LD_1LE0RG_0LC1LD_1LC0RA_1LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6766_18 : ~halts (TM_from_str "1RB0LB_0LC1LF_1LE1LD_1LE0RF_0RF1LA_---1RG_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RF_1RE1RD_1RE0LF_0LF1RA_---1LG_1LD1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6766_19 : ~halts (TM_from_str "1RB0LB_0LC1RG_1LD1RC_1RF0LE_0LD0LC_0RE0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LG_1RD1LC_1LF0RE_0RD0RC_0LE0LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6766_20 : ~halts (TM_from_str "1RB0LB_0RC1LF_1RD1RG_1RE0RB_0LF---_0LB1LF_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_1LD1LG_1LE0LB_0RF---_0RB1RF_0LC1LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6766_21 : ~halts (TM_from_str "1RB0LB_1LC0LG_0LE1RD_1LB0LA_1RF---_0RF1RD_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RG_0RE1LD_1RB0RA_1LF---_0LF1LD_0LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6766_22 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LD_1LA1RE_0RB0RF_0LG0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1RA0RD_1RA1LE_0LB0LF_0RG0LG_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6766_23 : ~halts (TM_from_str "1RB0LB_1LC0RF_1RE0LD_1LC1LD_0RG1RA_1LE1RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1LE0RD_1RC1RD_0LG1LA_1RE1LC_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6766_24 : ~halts (TM_from_str "1RB0LB_1LC1LB_0RD1LA_1RE1RD_1LE0RF_0RG0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RB_0LD1RA_1LE1LD_1RE0LF_0LG0LA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
