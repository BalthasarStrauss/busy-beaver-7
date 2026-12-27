(* CTL7D_4496.v — 19 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4496) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4496_00 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD0RG_0LA1LF_1LE0LF_1LD---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1LD0LG_0RA1RF_1RE0RF_1RD---_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4496_01 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD1RB_1RE0RD_0LB0LE_1LG1LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD1LB_1LE0LD_0RB0RE_1RG1RA_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4496_02 : ~halts (TM_from_str "1RB1LE_1RC1LG_1LD0RD_1RG0LA_0LF1LA_1RA1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RG_1RD0LD_1LG0RA_0RF1RA_1LA1RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4496_03 : ~halts (TM_from_str "1RB1RA_0RC0RF_1LD1LC_1LE1LG_0RB0LC_0RE1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LF_1RD1RC_1RE1RG_0LB0RC_0LE1LA_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4496_04 : ~halts (TM_from_str "1RB1RB_0RC0RE_1LD0LC_1LA---_0RE0RF_1LG0LD_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LE_1RD0RC_1RA---_0LE0LF_1RG0RD_0RG1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4496_05 : ~halts (TM_from_str "1RB1RB_1RC0RE_0LD0LF_1RE1LD_1RA0RF_0RG0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LE_0RD0RF_1LE1RD_1LA0LF_0LG0RC_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4496_06 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD0RF_0LE0RG_0LA1LE_1RA1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0RD_1RD0LF_0RE0LG_0RA1RE_1LA1LE_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4496_07 : ~halts (TM_from_str "1RB1RC_1LA0RC_0RC0RD_1LE0LG_0LE1LF_1LG0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LC_0LC0LD_1RE0RG_0RE1RF_1RG0RF_0RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4496_08 : ~halts (TM_from_str "1RB1RC_1LA1RF_1RA0RD_1LE0LC_0LF---_0RA0LG_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1LA0LD_1RE0RC_0RF---_0LA0RG_1RB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4496_09 : ~halts (TM_from_str "1RB1RC_1LC0RD_1LG0LD_0RD1RE_1RF---_0RB0RG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LD_1RG0RD_0LD1LE_1LF---_0LB0LG_0RA0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4496_10 : ~halts (TM_from_str "1RB1RC_1RC---_1LD1RG_0RG0LE_0LE1LF_1LB0LF_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1RD1LG_0LG0RE_0RE1RF_1RB0RF_0RA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4496_11 : ~halts (TM_from_str "1RB1RC_1RC0LD_0RD1RG_1LE1LF_1RD---_1RA0LG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_0LD1LG_1RE1RF_1LD---_1LA0RG_0LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4496_12 : ~halts (TM_from_str "1RB1RE_1LC0LE_---1RD_0RF1LB_1RA1RD_1RA0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RE_---1LD_0LF1RB_1LA1LD_1LA0RG_1RF0RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4496_13 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_1LE1LB_0RB---_0RC0RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD0RB_1RE1RB_0LB---_0LC0LG_1RC1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4496_14 : ~halts (TM_from_str "1RB1RF_1RC0LC_1LC0LD_---1LE_1RA0LE_0RF1RG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RC_1RC0RD_---1RE_1LA0RE_0LF1LG_1RD0RC") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4496_15 : ~halts (TM_from_str "1RB1RF_1RC0LE_0RD0RC_1LE1RD_1LA0LF_1RB1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_0LD0LC_1RE1LD_1RA0RF_1LB1RG_---1RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4496_16 : ~halts (TM_from_str "1RB1RG_0LC0RB_0LD1LC_0RE1LE_0LF0LD_1LG---_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LB_0RD1RC_0LE1RE_0RF0RD_1RG---_1LA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4496_17 : ~halts (TM_from_str "1RB1RG_1RC---_1RD1LE_1LC0RF_1LF0LE_0RF1RA_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1LD1RE_1RC0LF_1RF0RE_0LF1LA_1RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4496_18 : ~halts (TM_from_str "1RB1RG_1RC1RG_1LD0RC_0LE1LD_1LF1LA_0RB---_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LG_1RD0LC_0RE1RD_1RF1RA_0LB---_0LA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
