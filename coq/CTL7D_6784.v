(* CTL7D_6784.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6784) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6784_00 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD1LF_0RE---_1RG0RF_1LA0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD1RF_0LE---_1LG0LF_1RA0RG_1LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6784_01 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD0LC_1LB0RF_1LG0RA_0RE---_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0RD0RC_1RB0LF_1RG0LA_0LE---_0RC1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6784_02 : ~halts (TM_from_str "1RB1LC_1RC0LA_1RD0RG_1LE0RA_1LF1RE_0LB1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RA_1LD0LG_1RE0LA_1RF1LE_0RB1RF_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6784_03 : ~halts (TM_from_str "1RB1LC_1RC0LD_1LD0RF_1LC0LE_1RA1RE_---0RG_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RD_1RD0LF_1RC0RE_1LA1LE_---0LG_0LD0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6784_04 : ~halts (TM_from_str "1RB1LC_1RC1LA_0RD1LG_0LE0RE_1LB0LF_1LD---_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RA_0LD1RG_0RE0LE_1RB0RF_1RD---_0RA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6784_05 : ~halts (TM_from_str "1RB1LC_1RC1LF_1RD1LE_1LA0RG_0RD1RE_---0LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RF_1LD1RE_1RA0LG_0LD1LE_---0RG_0RA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6784_06 : ~halts (TM_from_str "1RB1LD_0LC0RA_1LE0RD_1LB---_1RF0LB_0RG0RE_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LA_1RE0LD_1RB---_1LF0RB_0LG0LE_1LC0LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6784_07 : ~halts (TM_from_str "1RB1LD_0LC0RG_0RA0LD_1LE---_0LF1RB_1LA0LD_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LG_0LA0RD_1RE---_0RF1LB_1RA0RD_1RC0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6784_08 : ~halts (TM_from_str "1RB1LD_0LC1RE_0LA0RD_1LA1LB_1LF0RB_1RD0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_0RA0LD_1RA1RB_1RF0LB_1LD0LG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6784_09 : ~halts (TM_from_str "1RB1LD_0RC1RB_1RD1RF_0LE1LG_1LA1LE_1LE0RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_1LD1LF_0RE1RG_1RA1RE_1RE0LC_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6784_10 : ~halts (TM_from_str "1RB1LD_0RC1RF_0RD1RB_1RE1RB_1LA0LE_0RG0LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_0LD1LB_1LE1LB_1RA0RE_0LG0RE_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6784_11 : ~halts (TM_from_str "1RB1LD_0RC1RF_0RD1RB_1RE1RB_1LA0LE_0RG0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_0LD1LB_1LE1LB_1RA0RE_0LG0RE_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6784_12 : ~halts (TM_from_str "1RB1LD_1LB0LC_1RD1RE_1RA1LC_0RF0RB_---0RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB0RC_1LD1LE_1LA1RC_0LF0LB_---0LG_0LB0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6784_13 : ~halts (TM_from_str "1RB1LD_1LB1RC_1RD0RB_1RE1RF_0RF0LE_1LG1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB1LC_1LD0LB_1LE1LF_0LF0RE_1RG1LA_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6784_14 : ~halts (TM_from_str "1RB1LD_1LC---_1LA1RC_0LC1LE_1LF1RG_0LA0RE_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_1RA1LC_0RC1RE_1RF1LG_0RA0LE_0LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6784_15 : ~halts (TM_from_str "1RB1LD_1LC---_1LD1RC_1LG1LE_1LA0RF_1LF1RE_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_1RD1LC_1RG1RE_1RA0LF_1RF1LE_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6784_16 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RE0LD_1LC0LF_1LA1RE_1RB1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_0LE0RD_1RC0RF_1RA1LE_1LB1RB_---0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6784_17 : ~halts (TM_from_str "1RB1LD_1LC0RG_0RE0LD_1LC0LF_1LA1RE_1RB1LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_0LE0RD_1RC0RF_1RA1LE_1LB1RB_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6784_18 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RE0LD_0LC---_1LF0LB_1LE1LA_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_1LE0RD_0RC---_1RF0RB_1RE1RA_1LF0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6784_19 : ~halts (TM_from_str "1RB1LD_1LC1LD_0LD0LC_1LA0LE_1RA1RF_0RG---_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RD_0RD0RC_1RA0RE_1LA1LF_0LG---_1LE1LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6784_20 : ~halts (TM_from_str "1RB1LD_1RC---_1LD1RC_1LG0LE_1LA0RF_1RE1RE_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RD1LC_1RG0RE_1RA0LF_1LE1LE_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6784_21 : ~halts (TM_from_str "1RB1LD_1RC0RA_1RD0RG_1RE1RF_1LA0RB_1LE0LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1LD0LG_1LE1LF_1RA0LB_1RE0RF_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6784_22 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0LC_1RE0LD_1RA0LF_1RG0RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0RC_1LE0RD_1LA0RF_1LG0LF_---1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6784_23 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD---_1RE1RG_1LA0LF_1RD1LA_0RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_0LD---_1LE1LG_1RA0RF_1LD1RA_0LF1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6784_24 : ~halts (TM_from_str "1RB1LD_1RC0RD_0LD1RF_1LE0LE_1LB0RD_0RA0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_0RD1LF_1RE0RE_1RB0LD_0LA0LG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
