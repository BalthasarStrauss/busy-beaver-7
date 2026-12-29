(* CTL7D_6272.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6272) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6272_00 : ~halts (TM_from_str "1RB0RB_1LC1LD_0LC1RA_1RF0RE_0RG0RD_1LE---_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RD_0RC1LA_1LF0LE_0LG0LD_1RE---_0LB1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6272_01 : ~halts (TM_from_str "1RB0RB_1LC1RE_0RB1LD_1RA0LG_0RF0LG_1LF0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0LB1RD_1LA0RG_0LF0RG_1RF0RD_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6272_02 : ~halts (TM_from_str "1RB0RB_1RC0RD_1LB1RE_0LD1LC_---1RF_1RA0LG_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LD_1RB1LE_0RD1RC_---1LF_1LA0RG_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6272_03 : ~halts (TM_from_str "1RB0RB_1RC1RF_1LD1RA_1LE0LD_0RA1LA_0LA1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LF_1RD1LA_1RE0RD_0LA1RA_0RA1LG_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6272_04 : ~halts (TM_from_str "1RB0RD_1LC---_1LD1RA_0RE0LG_0RF1RE_1LB0LD_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1RD1LA_0LE0RG_0LF1LE_1RB0RD_1RF0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6272_05 : ~halts (TM_from_str "1RB0RD_1LC0LA_0LC1RA_0RE---_0RF1LA_1RG0LG_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RA_0RC1LA_0LE---_0LF1RA_1LG0RG_1RG0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6272_06 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RA0LD_1LE0LF_1RA1LB_1RG---_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_0LA0RD_1RE0RF_1LA1RB_1LG---_1RG0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6272_07 : ~halts (TM_from_str "1RB0RD_1RC---_1LC0RA_0RE0LB_0RF1LC_1LG1RD_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1RC0LA_0LE0RB_0LF1RC_1RG1LD_0RG1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6272_08 : ~halts (TM_from_str "1RB0RD_1RC0LG_0LA---_1LE0LG_0LF0LG_1RF0RA_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RG_0RA---_1RE0RG_0RF0RG_1LF0LA_0LF1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6272_09 : ~halts (TM_from_str "1RB0RD_1RC0RC_1LC0RA_1RE0RB_1LF---_0LG0LE_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LC_1RC0LA_1LE0LB_1RF---_0RG0RE_0RF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6272_10 : ~halts (TM_from_str "1RB0RE_0RC1LE_1RD0LA_1LB1LD_1RC0LF_0LG1LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RE_1LD0RA_1RB1RD_1LC0RF_0RG1RB_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6272_11 : ~halts (TM_from_str "1RB0RE_1LC1RA_---1LD_0LE0RF_1LA0RA_1LE0LG_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_---1RD_0RE0LF_1RA0LA_1RE0RG_1RF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6272_12 : ~halts (TM_from_str "1RB0RE_1LC1RC_1RA0LD_1RC0LG_0RF---_1LG0LE_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LC_1LA0RD_1LC0RG_0LF---_1RG0RE_0LC0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6272_13 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD1LB_1LE1LC_1RA1LF_0RA0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD1RB_1RE1RC_1LA1RF_0LA0RG_---0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6272_14 : ~halts (TM_from_str "1RB0RE_1RC---_0RD0RC_1RE0LG_1LF0RE_0LF0RA_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_0LD0LC_1LE0RG_1RF0LE_0RF0LA_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6272_15 : ~halts (TM_from_str "1RB0RE_1RC1LA_1LC0LD_0LD1RA_0RF0RE_0RG0LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RA_1RC0RD_0RD1LA_0LF0LE_0LG0RC_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6272_16 : ~halts (TM_from_str "1RB0RE_1RC1LG_1LD0LA_---0LA_0RF1LC_1LB1RF_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RG_1RD0RA_---0RA_0LF1RC_1RB1LF_1RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6272_17 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD1RC_1LE0RF_0RA1LB_0RG1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD1LC_1RE0LF_0LA1RB_0LG1LA_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6272_18 : ~halts (TM_from_str "1RB0RF_1LC1RE_---0LD_1LE0LG_1LF0RB_1RA1RF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_---0RD_1RE0RG_1RF0LB_1LA1LF_1LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6272_19 : ~halts (TM_from_str "1RB0RF_1LC1RE_---1LD_0RE1LD_1RG1RA_0LD1LF_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_---1RD_0LE1RD_1LG1LA_0RD1RF_1RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6272_20 : ~halts (TM_from_str "1RB0RF_1RC0RB_1LD0RB_0LF1LE_0LE0RA_1LA1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LB_1RD0LB_0RF1RE_0RE0LA_1RA1RG_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6272_21 : ~halts (TM_from_str "1RB0RF_1RC1RF_1LD---_1LE1LD_0RA0LD_1LA0RG_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LF_1RD---_1RE1RD_0LA0RD_1RA0LG_1LE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6272_22 : ~halts (TM_from_str "1RB0RG_1LC1RD_0RB0LC_1RA1LE_1LF0LE_1LG---_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_0LB0RC_1LA1RE_1RF0RE_1RG---_0LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6272_23 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE0LD_0LB0RC_0RA0RF_0LC1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LE0RD_0RB0LC_0LA0LF_0RC1LD_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6272_24 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD1RD_1RE1RC_1LF1LE_0RA0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD1LD_1LE1LC_1RF1RE_0LA0RF_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
