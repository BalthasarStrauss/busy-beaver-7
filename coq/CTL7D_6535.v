(* CTL7D_6535.v — 21 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6535) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6535_00 : ~halts (TM_from_str "1RB1LG_0LC0LE_1LE0RD_1LB0RC_1RD1LF_0LA1RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RE_1RE0LD_1RB0LC_1LD1RF_0RA1LB_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6535_01 : ~halts (TM_from_str "1RB1LG_1LC0RE_1RE0LD_1LA0LD_1LF0RB_0LB0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1LE0RD_1RA0RD_1RF0LB_0RB0RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6535_02 : ~halts (TM_from_str "1RB1LG_1RC0RA_0LD0LF_0LE1LE_1LA1LC_---0RE_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_0RD0RF_0RE1RE_1RA1RC_---0LE_0LF1LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6535_03 : ~halts (TM_from_str "1RB1RA_0LC---_1LE1LD_1LC1RF_0RA0LD_0RG0LE_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC---_1RE1RD_1RC1LF_0LA0RD_0LG0RE_1LD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6535_04 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LD1LC_1LA1LG_1RF0LF_0RA1LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_0RD1RC_1RA1RG_1LF0RF_0LA1RB_1RF---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6535_05 : ~halts (TM_from_str "1RB1RA_1LC1RE_0RG1LD_1LE1LF_1LF1RC_1LA0LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0LG1RD_1RE1RF_1RF1LC_1RA0RD_---1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6535_06 : ~halts (TM_from_str "1RB1RC_1LA---_1RD0RC_1RE1RF_1LF0LE_0RG0LE_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA---_1LD0LC_1LE1LF_1RF0RE_0LG0RE_1LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6535_07 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RE1LD_0LF0RB_1LF0RG_1LA0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_0LE1RD_0RF0LB_1RF0LG_1RA0LC_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6535_08 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RG0LD_0LB1LB_0RD0RF_1RA---_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_0LG0RD_0RB1RB_0LD0LF_1LA---_1RE0LF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6535_09 : ~halts (TM_from_str "1RB1RC_1LC0RF_0RA0RD_1RF1RE_0LB1LE_1LG0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_0LA0LD_1LF1LE_0RB1RE_1RG0LA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6535_10 : ~halts (TM_from_str "1RB1RD_1LC1RA_1RB0LD_0RE0RF_1RA---_0LF0LG_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_1LB0RD_0LE0LF_1LA---_0RF0RG_1RE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6535_11 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA1LB_1RF0LC_0RA0LF_1RG0LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA1RB_1LF0RC_0LA0RF_1LG0RB_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6535_12 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD0LD_1RB0LE_0LC0LB_1RG---_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_1RD0RD_1LB0RE_0RC0RB_1LG---_0LA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6535_13 : ~halts (TM_from_str "1RB1RE_0RC0LA_1RD1RA_1LC0LF_1LD0RG_0LD0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RA_1LD1LA_1RC0RF_1RD0LG_0RD0LA_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6535_14 : ~halts (TM_from_str "1RB1RE_1LC1LA_0RA0LD_0LB0LC_0RA1RF_1RG---_0RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_0LA0RD_0RB0RC_0LA1LF_1LG---_0LC0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6535_15 : ~halts (TM_from_str "1RB1RF_0LC---_0RA1LD_1LE0RG_1LC0LE_1LC1RD_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_0LA1RD_1RE0LG_1RC0RE_1RC1LD_1LA1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6535_16 : ~halts (TM_from_str "1RB1RF_0LC0LD_0RD1LB_1LA0RE_1RA---_0RG0LC_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RD_0LD1RB_1RA0LE_1LA---_0LG0RC_1RB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6535_17 : ~halts (TM_from_str "1RB1RF_0RC1RF_1LD0RG_0LD0LE_1LF0RC_0RA1RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LF_1RD0LG_0RD0RE_1RF0LC_0LA1LE_1RF---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6535_18 : ~halts (TM_from_str "1RB1RF_1RC0LD_0RD1RG_1LE0LA_1RD---_1LF0LG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_0LD1LG_1RE0RA_1LD---_1RF0RG_0LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6535_19 : ~halts (TM_from_str "1RB1RF_1RC0RC_1RD0RG_1LE1LF_0LF0LD_1RA0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LC_1LD0LG_1RE1RF_0RF0RD_1LA0LE_0RF---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6535_20 : ~halts (TM_from_str "1RB1RG_1LC0RB_1RF0LD_0LE0LC_1LF1LF_1LC1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_1LF0RD_0RE0RC_1RF1RF_1RC1LA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
