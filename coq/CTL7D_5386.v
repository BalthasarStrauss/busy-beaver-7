(* CTL7D_5386.v — 20 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5386) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5386_00 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RA1LD_0LE---_0RB1LG_0LC0RA_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_1LA1RD_0RE---_0LB1RG_0RC0LA_1RE0LC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5386_01 : ~halts (TM_from_str "1RB1RF_1RC0LF_1RD0LE_1LC0RF_1LC1LE_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RF_1LD0RE_1RC0LF_1RC1RE_1LG1RF_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5386_02 : ~halts (TM_from_str "1RB1RG_0LC0LA_0RD1LB_1RE1RD_0RA0RF_1RD0LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RA_0LD1RB_1LE1LD_0LA0LF_1LD0RC_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5386_03 : ~halts (TM_from_str "1RB1RG_0LC0LA_0RE1LD_1LC1LB_1RA1RF_---0RE_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RA_0LE1RD_1RC1RB_1LA1LF_---0LE_0RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5386_04 : ~halts (TM_from_str "1RB1RG_0LC0LA_0RE1LD_1LC1LB_1RA1RF_---0RE_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RA_0LE1RD_1RC1RB_1LA1LF_---0LE_0LG1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5386_05 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LF0LD_1LE1LB_1LB---_0RA0RD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LD_1RF0RD_1RE1RB_1RB---_0LA0LD_1LA0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5386_06 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LF0LD_1LE1LB_1LB---_0RA1RD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LD_1RF0RD_1RE1RB_1RB---_0LA1LD_1LA0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5386_07 : ~halts (TM_from_str "1RB1RG_0LC0RD_1RC1LB_1RA1RE_1LE0LF_0LB---_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LD_1LC1RB_1LA1LE_1RE0RF_0RB---_0RB0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5386_08 : ~halts (TM_from_str "1RB1RG_0LC0RE_1LA0LD_1LC1LD_---0RF_1RA0RD_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LE_1RA0RD_1RC1RD_---0LF_1LA0LD_0LA1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5386_09 : ~halts (TM_from_str "1RB1RG_0LC1RE_1LD1LC_0LE0LC_1LF---_1RA1RF_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LE_1RD1RC_0RE0RC_1RF---_1LA1LF_0LF0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5386_10 : ~halts (TM_from_str "1RB1RG_0RC1LF_0RD0RA_1RE0LB_0LF1RD_1RA1LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RF_0LD0LA_1LE0RB_0RF1LD_1LA1RE_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5386_11 : ~halts (TM_from_str "1RB1RG_1LC0LB_1LD1LB_1RE1LE_1RA0RF_---1RG_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1RD1RB_1LE1RE_1LA0LF_---1LG_0LD0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5386_12 : ~halts (TM_from_str "1RB1RG_1LC0LF_0RD1LB_---1RE_1RA0RD_1LC0LA_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_0LD1RB_---1LE_1LA0LD_1RC0RA_1RG0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5386_13 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LD0LB_1RE0LC_1RF0RD_0LB0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RD0RB_1LE0RC_1LF0LD_0RB0LE_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5386_14 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RE1LD_0LC0LB_0RF1RC_1LD1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0LE1RD_0RC0RB_0LF1LC_1RD1LA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5386_15 : ~halts (TM_from_str "1RB1RG_1LC0RG_0LF0LD_1LE---_1LB1RE_1RD0LD_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_0RF0RD_1RE---_1RB1LE_1LD0RD_1RC0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5386_16 : ~halts (TM_from_str "1RB1RG_1LC0RG_0LF0LD_1LE---_1LB1RE_1RD0LD_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LG_0RF0RD_1RE---_1RB1LE_1LD0RD_1RF0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5386_17 : ~halts (TM_from_str "1RB1RG_1LC1RB_---0RD_1LA1RE_1RF1RC_1LA1LA_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LB_---0LD_1RA1LE_1LF1LC_1RA1RA_0RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5386_18 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RE0RD_1LA1RC_1LF0LD_1LA0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LB_1LE0LD_1RA1LC_1RF0RD_1RA0RG_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5386_19 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD1RC_0RB0LE_0LF0LC_0RB1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD1LC_0LB0RE_0RF0RC_0LB1LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
