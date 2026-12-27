(* CTL7D_4519.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4519) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4519_00 : ~halts (TM_from_str "1RB0LG_1LC0RF_1RD0LD_1LB0RE_1LB0RC_1LF1LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1LD0RD_1RB0LE_1RB0LC_1RF1RA_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4519_01 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1LD_0LE1LD_1RA0LC_0RA0RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1RD_0RE1RD_1LA0RC_0LA0LE_1LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4519_02 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_1LE1LG_0LC---_1RA---_1RC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_1RE1RG_0RC---_1LA---_1LC0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4519_03 : ~halts (TM_from_str "1RB0RA_0RC1LG_1RD0LE_1RE0RB_0LF1LA_1LC1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1RG_1LD0RE_1LE0LB_0RF1RA_1RC1LF_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4519_04 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LD0LC_0RE1LF_0RB0LE_1LG0LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0RD0RC_0LE1RF_0LB0RE_1RG0RF_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4519_05 : ~halts (TM_from_str "1RB0RC_0RC0RB_1LD0LE_0LA0LD_1LE1LF_0LG---_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LB_1RD0RE_0RA0RD_1RE1RF_0RG---_0LA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4519_06 : ~halts (TM_from_str "1RB0RC_1RC---_1LD1RG_0RA0LE_0LE1LF_1LB0LF_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD1LG_0LA0RE_0RE1RF_1RB0RF_1RD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4519_07 : ~halts (TM_from_str "1RB0RD_1LC0LB_0LF1RA_1LE0LC_0LE1LB_1RG---_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RB_0RF1LA_1RE0RC_0RE1RB_1LG---_0LG0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4519_08 : ~halts (TM_from_str "1RB0RD_1RC0LD_0RD1RG_1LE0LA_0LF---_0RB0LB_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RD_0LD1LG_1RE0RA_0RF---_0LB0RB_1RC0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4519_09 : ~halts (TM_from_str "1RB0RE_0LC0LF_0RE1LD_1LB1LG_1RA0RA_---0LB_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RF_0LE1RD_1RB1RG_1LA0LA_---0RB_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4519_10 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LD0LC_1RA---_0RE0RF_1LG0LC_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1RD0RC_1LA---_0LE0LF_1RG0RC_0RG1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4519_11 : ~halts (TM_from_str "1RB0RF_1LB1LC_1LA1LD_1RE0LE_---1RF_0RG0RF_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB1RC_1RA1RD_1LE0RE_---1LF_0LG0LF_0RC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4519_12 : ~halts (TM_from_str "1RB0RF_1LC1LB_0RE0LD_1LC0RF_---1RA_1RD1RG_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0LE0RD_1RC0LF_---1LA_1LD1LG_0LC1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4519_13 : ~halts (TM_from_str "1RB0RF_1LC1LD_1LF1RB_---1LE_0RF1LC_1RG0LB_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_1RF1LB_---1RE_0LF1RC_1LG0RB_0LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4519_14 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LG0LD_1RA0LE_0RF0LF_1RD1LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RG0RD_1LA0RE_0LF0RF_1LD1RC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4519_15 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RE1RD_1LA0LD_0LA0RB_1LG---_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0LE1LD_1RA0RD_0RA0LB_1RG---_0RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4519_16 : ~halts (TM_from_str "1RB0RF_1RC1RC_1RD0RA_0LE0LF_1RA1LE_0RG0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LC_1LD0LA_0RE0RF_1LA1RE_0LG0RD_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4519_17 : ~halts (TM_from_str "1RB0RG_0LC---_0LA1LD_0LE1LC_1RF1RE_0RA0LD_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_0RA1RD_0RE1RC_1LF1LE_0LA0RD_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4519_18 : ~halts (TM_from_str "1RB0RG_0LC0LD_1RF1RD_1LE0RC_1RA0LB_0RA1LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RD_1LF1LD_1RE0LC_1LA0RB_0LA1RC_1LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4519_19 : ~halts (TM_from_str "1RB0RG_0LC0RF_1RF0LD_0RE1LE_1LC0LF_1RA1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LF_1LF0RD_0LE1RE_1RC0RF_1LA1LB_---0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4519_20 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LE0LD_1RE0LF_0RF---_0RG1LA_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RE0RD_1LE0RF_0LF---_0LG1RA_0LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4519_21 : ~halts (TM_from_str "1RB1LA_1LA0RC_0RC0RD_1LE0LG_0LE1LF_1LG0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0LC_0LC0LD_1RE0RG_0RE1RF_1RG0RF_0RB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4519_22 : ~halts (TM_from_str "1RB1LB_1LB1LC_1LD0LA_0RE0LG_1RB1RF_1RC0RF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RB1RC_1RD0RA_0LE0RG_1LB1LF_1LC0LF_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4519_23 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LD0RF_0RF0LE_0LA1LE_1RG0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_1RD0LF_0LF0RE_0RA1RE_1LG0RA_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4519_24 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LD0RF_1RB0LE_0LA1LE_0RG1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_1RD0LF_1LB0RE_0RA1RE_0LG1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
