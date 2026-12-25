(* CTL7D_528.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 528) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_528_00 : ~halts (TM_from_str "1RB0RB_1LC0RG_1LE1LD_1LC1RF_0LF0LB_1RF0RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_1RE1RD_1RC1LF_0RF0RB_1LF0LA_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_528_01 : ~halts (TM_from_str "1RB0RB_1LC0RG_1RA1LD_0LE1LG_0LF0LE_0LB---_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_1LA1RD_0RE1RG_0RF0RE_0RB---_1LD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_528_02 : ~halts (TM_from_str "1RB0RB_1LC0RG_1RE0LD_1LC0LB_0RF0RC_1RA0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_1LE0RD_1RC0RB_0LF0LC_1LA0LA_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_528_03 : ~halts (TM_from_str "1RB0RB_1LC0RG_1RE0LD_1LC0LF_1RA0RC_1RF1LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_1LE0RD_1RC0RF_1LA0LC_1LF1RD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_528_04 : ~halts (TM_from_str "1RB0RB_1LC0RG_1RE1LD_0LB0LC_---1RF_1RA0RG_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_1LE1RD_0RB0RC_---1LF_1LA0LG_1RD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_528_05 : ~halts (TM_from_str "1RB0RB_1LC0RG_1RF0LD_0RE0LC_1LC1LA_1RA1RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_1LF0RD_0LE0RC_1RC1RA_1LA1LE_1LF---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_528_06 : ~halts (TM_from_str "1RB0RB_1LC0RG_1RF0LD_1LE1LE_1RA0LB_1RE0RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_1LF0RD_1RE1RE_1LA0RB_1LE0LC_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_528_07 : ~halts (TM_from_str "1RB0RB_1LC1LB_0LD0LC_1RD0RE_1RF0LB_1LA1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RB_0RD0RC_1LD0LE_1LF0RB_1RA1LG_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_528_08 : ~halts (TM_from_str "1RB0RB_1LC1LB_0RD0LC_1LE1RF_1LA0RB_---1RG_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RB_0LD0RC_1RE1LF_1RA0LB_---1LG_0LE0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_528_09 : ~halts (TM_from_str "1RB0RB_1LC1LB_1RF1LD_0LE1LD_0RC1LG_---0RA_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RB_1LF1RD_0RE1RD_0LC1RG_---0LA_1RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_528_10 : ~halts (TM_from_str "1RB0RB_1LC1LC_1LA0LD_1RE0LE_0RF0LG_1LC1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RC_1RA0RD_1LE0RE_0LF0RG_1RC1LE_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_528_11 : ~halts (TM_from_str "1RB0RB_1LC1LC_1RG1RD_0RA1LE_0RA1LF_1LD0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RC_1LG1LD_0LA1RE_0LA1RF_1RD0RE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_528_12 : ~halts (TM_from_str "1RB0RB_1LC1LD_0LA0RB_0LE---_1RF0LF_0RG1LA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RD_0RA0LB_0RE---_1LF0RF_0LG1RA_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_528_13 : ~halts (TM_from_str "1RB0RB_1LC1LD_0LD0LB_0LE1RF_1RE0LB_0RA1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RD_0RD0RB_0RE1LF_1LE0RB_0LA1LG_0RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_528_14 : ~halts (TM_from_str "1RB0RB_1LC1LE_0LA0LD_1RE0LF_0RE1RF_0RB1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_0RA0RD_1LE0RF_0LE1LF_0LB1RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_528_15 : ~halts (TM_from_str "1RB0RB_1LC1LE_0LF0LD_0LE0LG_1RE0RA_1LF1LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_0RF0RD_0RE0RG_1LE0LA_1RF1RC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_528_16 : ~halts (TM_from_str "1RB0RB_1LC1LE_1LA1LD_1LB1RE_0LB0RF_0RG1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_1RA1RD_1RB1LE_0RB0LF_0LG1RF_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_528_17 : ~halts (TM_from_str "1RB0RB_1LC1LE_1LA1LD_1LB1RE_0LB0RF_0RG1RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_1RA1RD_1RB1LE_0RB0LF_0LG1LC_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_528_18 : ~halts (TM_from_str "1RB0RB_1LC1LE_1LB0LD_1LE0LG_1RF1LE_0LA0RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_1RB0RD_1RE0RG_1LF1RE_0RA0LE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_528_19 : ~halts (TM_from_str "1RB0RB_1LC1LE_1LD0LC_0RA1LC_0RF1LG_1RA1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_1RD0RC_0LA1RC_0LF1RG_1LA1LF_---0RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_528_20 : ~halts (TM_from_str "1RB0RB_1LC1LE_1LF1LD_1LA1LB_0LB0LC_1RG0RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_1RF1RD_1RA1RB_0RB0RC_1LG0LA_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_528_21 : ~halts (TM_from_str "1RB0RB_1LC1LF_0LD1RA_---0LE_1LA0LG_0LC0RC_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RF_0RD1LA_---0RE_1RA0RG_0RC0LC_1RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_528_22 : ~halts (TM_from_str "1RB0RB_1LC1LF_0LF0LD_1LE---_1RE0LB_0LE1RG_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RF_0RF0RD_1RE---_1LE0RB_0RE1LG_0LA1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_528_23 : ~halts (TM_from_str "1RB0RB_1LC1LF_1RA1LD_1RE1LC_0RA0LD_0RG---_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RF_1LA1RD_1LE1RC_0LA0RD_0LG---_0RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_528_24 : ~halts (TM_from_str "1RB0RB_1LC1LG_0LA1RD_0RB1LE_---0LF_1RA0LD_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RG_0RA1LD_0LB1RE_---0RF_1LA0RD_0LC0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
