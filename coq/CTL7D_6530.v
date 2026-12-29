(* CTL7D_6530.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6530) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6530_00 : ~halts (TM_from_str "1RB1LC_1RC1RD_1RD0RG_0LE0RB_0LA1LF_1LE0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LD_1LD0LG_0RE0LB_0RA1RF_1RE0RE_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6530_01 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LD0RG_1LE0LD_0RF1RB_1LA1RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1RD0LG_1RE0RD_0LF1LB_1RA1LE_1LE---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6530_02 : ~halts (TM_from_str "1RB1LD_1RC1RF_0LA0RG_0LA1RE_---0LB_1LE0RD_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LF_0RA0LG_0RA1LE_---0RB_1RE0LD_1LB0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6530_03 : ~halts (TM_from_str "1RB1LE_1LC0LA_0LG0RD_0RE0RE_1LF0RB_0LB---_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RA_0RG0LD_0LE0LE_1RF0LB_0RB---_1LD0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6530_04 : ~halts (TM_from_str "1RB1LF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_---0LG_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_---0RG_0LB0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6530_05 : ~halts (TM_from_str "1RB1LF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_---1RG_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_---1LG_0RB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6530_06 : ~halts (TM_from_str "1RB1LF_0LC0RE_1RE0LD_1LC1LE_0RA1LA_1LB1LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LE_1LE0RD_1RC1RE_0LA1RA_1RB1RG_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6530_07 : ~halts (TM_from_str "1RB1LF_0LC1RE_1LF0RD_1LE---_0RB1RG_1LE0LD_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LE_1RF0LD_1RE---_0LB1LG_1RE0RD_0LC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6530_08 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0LF_1LE0LA_0LD0RF_1RA0RD_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1LD0RF_1RE0RA_0RD0LF_1LA0LD_0RC1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6530_09 : ~halts (TM_from_str "1RB1RA_0LC---_1RA1LD_1LC1RE_0RG0LF_1LD0LD_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC---_1LA1RD_1RC1LE_0LG0RF_1RD0RD_1LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6530_10 : ~halts (TM_from_str "1RB1RA_0RC0RF_1RD1RG_1LE1LD_0RA0LD_1LE1RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LF_1LD1LG_1RE1RD_0LA0RD_1RE1LB_0LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6530_11 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA1LD_1RE1LG_0LC1LE_0RA0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0LA1RD_1LE1RG_0RC1RE_0LA0RC_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6530_12 : ~halts (TM_from_str "1RB1RC_0LC1RC_0RA1RD_1LC0RE_1LF0RG_0LF0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1LC_0LA1LD_1RC0LE_1RF0LG_0RF0RD_1RC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6530_13 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0LD_0LE1RG_0RA0LF_1LE1LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0RD_0RE1LG_0LA0RF_1RE1RF_0LA1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6530_14 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD1RD_0LE0RF_1RA0LD_0LB0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_1RD1LD_0RE0LF_1LA0RD_0RB0RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6530_15 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RE1LD_1RB0RB_1LF0RG_1LD0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_0LE1RD_1LB0LB_1RF0LG_1RD0RF_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6530_16 : ~halts (TM_from_str "1RB1RD_0LC0LD_1RA1LB_1LG0RE_1RF1LC_0RA0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0RD_1LA1RB_1RG0LE_1LF1RC_0LA0RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6530_17 : ~halts (TM_from_str "1RB1RD_1LC1LB_1LD0LB_0RE0LA_0RF0RA_1RG1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1RD0RB_0LE0RA_0LF0LA_1LG1RF_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6530_18 : ~halts (TM_from_str "1RB1RE_0LC0LG_0RD1LB_1RA---_0RF1RF_1LG0RD_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RG_0LD1RB_1LA---_0LF1LF_1RG0LD_0RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6530_19 : ~halts (TM_from_str "1RB1RE_0LC0RF_1RA1LD_0RE0LD_1LC0RB_0RG---_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LF_1LA1RD_0LE0RD_1RC0LB_0LG---_1LG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6530_20 : ~halts (TM_from_str "1RB1RE_1LC0RF_0RA0LD_0LB1LG_1RC0RA_0LC---_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0LA0RD_0RB1RG_1LC0LA_0RC---_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6530_21 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LE1RD_0LF0RC_0LF---_1RG0LD_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1RE1LD_0RF0LC_0RF---_1LG0RD_1LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6530_22 : ~halts (TM_from_str "1RB1RE_1LC1LB_1RD0LB_0RA1RA_1RF0RD_0RA1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1LD0RB_0LA1LA_1LF0LD_0LA1LG_1RE---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6530_23 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RE_1LC1LA_1RF0LF_1LE0LG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LE_1RC1RA_1LF0RF_1RE0RG_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6530_24 : ~halts (TM_from_str "1RB1RE_1RC0RC_1LD0LE_0RA1LE_1LC1RF_0RB0RG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LC_1RD0RE_0LA1RE_1RC1LF_0LB0LG_---0RF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
