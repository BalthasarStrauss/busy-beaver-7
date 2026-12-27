(* CTL7D_3362.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3362) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3362_00 : ~halts (TM_from_str "1RB0RG_0LC1RB_1RD1LC_1RA1LE_---0LF_0RG0LD_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LB_1LD1RC_1LA1RE_---0RF_0LG0RD_1RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3362_01 : ~halts (TM_from_str "1RB0RG_0RC---_0RD1RB_1LC1RE_1LF0LA_0LA0LG_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_0LD1LB_1RC1LE_1RF0RA_0RA0RG_0RE0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3362_02 : ~halts (TM_from_str "1RB0RG_0RC0LD_1RD0RF_1LE1RA_1LF0LF_1LC0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RD_1LD0LF_1RE1LA_1RF0RF_1RC0RE_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3362_03 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD1RB_1LB0RA_1LF0LA_1LC0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD1LB_1RB0LA_1RF0RA_1RC0RF_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3362_04 : ~halts (TM_from_str "1RB0RG_0RC0RE_1RD0LF_1RE0LF_1LD0RA_1LD1LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_1LD0RF_1LE0RF_1RD0LA_1RD1RC_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3362_05 : ~halts (TM_from_str "1RB0RG_0RC1LC_1RD1RE_1LB0LD_0RA1RF_0RB0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RC_1LD1LE_1RB0RD_0LA1LF_0LB0RF_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3362_06 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LA1RF_1LE0RE_1RA0LF_0LD0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LD_1RA1LF_1RE0LE_1LA0RF_0RD0RF_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3362_07 : ~halts (TM_from_str "1RB0RG_1LC---_0RD1RC_1RE0LD_1LF1RA_1LD1LF_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0LD1LC_1LE0RD_1RF1LA_1RD1RF_1RF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3362_08 : ~halts (TM_from_str "1RB0RG_1LC---_1RF0LD_1RE0LC_0RF0RA_0LG1LG_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LF0RD_1LE0RC_0LF0LA_0RG1RG_1RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3362_09 : ~halts (TM_from_str "1RB0RG_1LC0RA_0RC0LD_1LE1RC_0LF0LE_0RA0LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_0LC0RD_1RE1LC_0RF0RE_0LA0RD_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3362_10 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RF0LD_1LA1LE_0RC---_1LG0LD_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_0LF0RD_1RA1RE_0LC---_1RG0RD_0RF1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3362_11 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD0LD_1RA0LC_0RF0LC_0LC0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LD0RD_1LA0RC_0LF0RC_0RC0RD_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3362_12 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RA0LD_1LE---_0LC0LB_0RC1RD_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_0LA0RD_1RE---_0RC0RB_0LC1LD_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3362_13 : ~halts (TM_from_str "1RB0RG_1LC0RF_1RA0LD_0LE0LG_0RC0LB_1LC---_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1LA0RD_0RE0RG_0LC0RB_1RC---_1LC1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3362_14 : ~halts (TM_from_str "1RB0RG_1LC0RG_---0LD_0LE0LB_1LF1LG_1LG0RD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LG_---0RD_0RE0RB_1RF1RG_1RG0LD_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3362_15 : ~halts (TM_from_str "1RB0RG_1LC1LB_1LE1RD_0LB1LD_1RF1RB_---0RA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_1RE1LD_0RB1RD_1LF1LB_---0LA_1RC1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3362_16 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LF0LD_0LE0LC_0RC---_1LA1LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RF0RD_0RE0RC_0LC---_1RA1RG_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3362_17 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RD0LC_1LE0RB_0LF0LE_1LC0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1LD0RC_1RE0LB_0RF0RE_1RC0LE_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3362_18 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD0LC_1LA1LG_1RB0RF_1RA---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD0RC_1RA1RG_1LB0LF_1LA---_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3362_19 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RA1LD_1LE0LC_1RF0RF_1RA0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1LA1RD_1RE0RC_1LF0LF_1LA0RD_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3362_20 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RD0LC_0LE1RE_1RA1LF_0LB0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1LD0RC_0RE1LE_1LA1RF_0RB0RE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3362_21 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LE1LD_0LC1LG_0RF---_1RA0RA_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0RE1RD_0RC1RG_0LF---_1LA0LA_1LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3362_22 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE0LD_1LC0LC_0RA0RD_1RA1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LE0RD_1RC0RC_0LA0LD_1LA1LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3362_23 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RE_1LG0LC_1RF0LF_1RD1LA_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD0LE_1RG0RC_1LF0RF_1LD1RA_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3362_24 : ~halts (TM_from_str "1RB0RG_1RC0LD_1RD0RB_1LE1RA_0LF0LE_1LB0RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1LD0LB_1RE1LA_0RF0RE_1RB0LD_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
