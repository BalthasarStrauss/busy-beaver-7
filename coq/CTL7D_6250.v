(* CTL7D_6250.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6250) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6250_00 : ~halts (TM_from_str "1RB1LF_1RC1LE_0RD---_1LD0LE_0LE1RA_0RG0RF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_0LD---_1RD0RE_0RE1LA_0LG0LF_1LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6250_01 : ~halts (TM_from_str "1RB1LF_1RC1LE_1LD0RD_1LE0RC_0LA0LE_---1LG_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_1RD0LD_1RE0LC_0RA0RE_---1RG_0RB1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6250_02 : ~halts (TM_from_str "1RB1LG_0RC1RC_1LD0RC_0RB0LE_1LF---_1LA0LG_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LC_1RD0LC_0LB0RE_1RF---_1RA0RG_0RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6250_03 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RE0LD_1LE1LA_1RF1LB_1RB0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1LE0RD_1RE1RA_1LF1RB_1LB0LA_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6250_04 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LD0RF_1RG0RE_---1LF_0LF1RD_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1RD0LF_1LG0LE_---1RF_0RF1LD_0LB0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6250_05 : ~halts (TM_from_str "1RB1RA_0LC1LE_1LA1LD_1LC0LC_1LG1RF_---0RE_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RE_1RA1RD_1RC0RC_1RG1LF_---0LE_0LB0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6250_06 : ~halts (TM_from_str "1RB1RA_1LC0RB_1LE1LD_1RE---_0LC0LF_1LG0RA_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1RE1RD_1LE---_0RC0RF_1RG0LA_1LF0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6250_07 : ~halts (TM_from_str "1RB1RA_1RC0RB_0RD0LF_0RE---_1LF1RF_1LG1LG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_0LD0RF_0LE---_1RF1LF_1RG1RG_1RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6250_08 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LD1RE_1LC1LA_0RG1LF_0LE0RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RD1LE_1RC1RA_0LG1RF_0RE0LF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6250_09 : ~halts (TM_from_str "1RB1RD_0LB1LC_0LD0RA_0RA1LE_0LF0LG_1RD0RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB1RC_0RD0LA_0LA1RE_0RF0RG_1LD0LF_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6250_10 : ~halts (TM_from_str "1RB1RD_0LC0LE_1LF0LD_1LE1RC_1LB---_1RG0RF_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0RE_1RF0RD_1RE1LC_1RB---_1LG0LF_1RC1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6250_11 : ~halts (TM_from_str "1RB1RD_0RC0RB_0RD0LG_1LE1RF_0LE1LA_1RC---_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LB_0LD0RG_1RE1LF_0RE1RA_1LC---_1RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6250_12 : ~halts (TM_from_str "1RB1RD_0RC1LB_1LD1RG_1LE1RA_0RF0LE_1LD0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RB_1RD1LG_1RE1LA_0LF0RE_1RD0LD_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6250_13 : ~halts (TM_from_str "1RB1RD_1LC0LG_0RA1LB_1RE1RA_0LF---_0LG0RG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_0LA1RB_1LE1LA_0RF---_0RG0LG_1LC0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6250_14 : ~halts (TM_from_str "1RB1RD_1LC0RD_1LA1LC_1RA1RE_1LE0LF_0RG1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_1RA1RC_1LA1LE_1RE0RF_0LG1RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6250_15 : ~halts (TM_from_str "1RB1RD_1LC1LD_0LC1RA_1LE---_0RG0RF_1RD0RE_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RD_0RC1LA_1RE---_0LG0LF_1LD0LE_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6250_16 : ~halts (TM_from_str "1RB1RD_1LC1LE_0LG1RA_1LD0LC_0RF0RE_0RB0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_0RG1LA_1RD0RC_0LF0LE_0LB0RD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6250_17 : ~halts (TM_from_str "1RB1RD_1LC1LF_0LE1RA_0RB0RD_0LC1RD_1LA1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0RE1LA_0LB0LD_0RC1LD_1RA1RG_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6250_18 : ~halts (TM_from_str "1RB1RD_1RC0LC_1LC1LA_1RE0LA_1RG1LF_0RB0RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_1RC1RA_1LE0RA_1LG1RF_0LB0LF_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6250_19 : ~halts (TM_from_str "1RB1RD_1RC0LF_1RD1LF_1RE1RG_0LC---_1LG1LA_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_1LD1RF_1LE1LG_0RC---_1RG1RA_0LC0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6250_20 : ~halts (TM_from_str "1RB1RD_1RC0RE_1RD1RG_1LE0RE_1RD0LF_1LB0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1LD1LG_1RE0LE_1LD0RF_1RB0RA_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6250_21 : ~halts (TM_from_str "1RB1RD_1RC1LF_1LA1LG_0LD1RE_0RF0RE_1LD1LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RF_1RA1RG_0RD1LE_0LF0LE_1RD1RC_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6250_22 : ~halts (TM_from_str "1RB1RE_0RC0LD_1RD---_1LD1LA_1RF0RE_0RG1LG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_1LD---_1RD1RA_1LF0LE_0LG1RG_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6250_23 : ~halts (TM_from_str "1RB1RE_0RC0LG_0LD---_1RE1RG_0RF0RE_1LC0RB_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RG_0RD---_1LE1LG_0LF0LE_1RC0LB_1RG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6250_24 : ~halts (TM_from_str "1RB1RE_1LC1LB_0RD0LC_1RA0RG_0RF0LG_0LD1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0LD0RC_1LA0LG_0LF0RG_0RD1RB_---1LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
