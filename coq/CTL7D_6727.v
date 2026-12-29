(* CTL7D_6727.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6727) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6727_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RF_1RE1LE_0LA0LE_1RG---_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LF_1LE1RE_0RA0RE_1LG---_0RC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6727_01 : ~halts (TM_from_str "1RB0LD_1RC0RB_1RD0RG_0RE1LE_1LF0LF_0LA1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1LD0LG_0LE1RE_1RF0RF_0RA1LA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6727_02 : ~halts (TM_from_str "1RB0LD_1RC0RD_1RD---_1RE1LA_1RF0LA_1LE0RG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LD_1LD---_1LE1RA_1LF0RA_1RE0LG_1LA1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6727_03 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LA1RA_1LC0RD_1RF1RF_1RD1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_0RA1LA_1RC0LD_1LF1LF_1LD1LG_0LD---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6727_04 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RD_1LA0LD_0LF0RF_0RB0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LD_1RA0RD_0RF0LF_0LB0LG_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6727_05 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RG_1RB1LD_0LF1RE_1LB0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1LG_1LB1RD_0RF1LE_1RB0RB_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6727_06 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD0RD_1LA0LD_0LF0RF_0RB0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD0LD_1RA0RD_0RF0LF_0LB0LG_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6727_07 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1LB_1LB1LE_0LD1LG_0RA1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA1RB_1RB1RE_0RD1RG_0LA1LA_1RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6727_08 : ~halts (TM_from_str "1RB0LD_1RC1LB_1RD0LE_1LA0LA_1RB1RF_0RE1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RB_1LD0RE_1RA0RA_1LB1LF_0LE1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6727_09 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LC0LD_1RA1RE_0RF0RA_---0RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RC0RD_1LA1LE_0LF0LA_---0LG_0LC0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6727_10 : ~halts (TM_from_str "1RB0LD_1RC1LE_1RD0RB_1LA0RC_0LF0LA_1LD1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1LD0LB_1RA0LC_0RF0RA_1RD1RG_1RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6727_11 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LD0RE_0LA1LD_1LA1RE_1RE0RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_1RD0LE_0RA1RD_1RA1LE_1LE0LG_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6727_12 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LA1RE_0LA1LE_0RC0RA_0RG---_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RA1LE_0RA1RE_0LC0LA_0LG---_1LC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6727_13 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD---_1LB0LE_1RF1LE_1RA0RG_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD---_1RB0RE_1LF1RE_1LA0LG_1RA1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6727_14 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD---_1RE0LE_1RF1LE_1RA0RG_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD---_1LE0RE_1LF1RE_1LA0LG_1RA1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6727_15 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD1RG_1LA0LE_1LA0RB_1RB---_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1LD1LG_1RA0RE_1RA0LB_1LB---_1LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6727_16 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD0RB_1LB0LE_0LG0LF_0LD---_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD0LB_1RB0RE_0RG0RF_0RD---_0LA1RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6727_17 : ~halts (TM_from_str "1RB0LE_0LC1LA_1RC0RD_1LB1RD_1LF0LC_0LB0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RA_1LC0LD_1RB1LD_1RF0RC_0RB0RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6727_18 : ~halts (TM_from_str "1RB0LE_0LC1LG_1LD1LC_1RE0LB_0RF1RE_1RA0LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RG_1RD1RC_1LE0RB_0LF1LE_1LA0RE_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6727_19 : ~halts (TM_from_str "1RB0LE_0LC1RC_1LD0RC_1LA0RE_1RG1LF_1LE1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LC_1RD0LC_1RA0LE_1LG1RF_1RE1RC_---1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6727_20 : ~halts (TM_from_str "1RB0LE_0LC1RC_1LD0RC_1LA1LE_0RG0LF_1LG---_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LC_1RD0LC_1RA1RE_0LG0RF_1RG---_1RC0LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6727_21 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RA1LD_1LC1RF_0RA1RC_---0RG_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LF_1LA1RD_1RC1LF_0LA1LC_---0LG_1LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6727_22 : ~halts (TM_from_str "1RB0LE_0RC0LC_0LD0RE_1LE1LG_0RF1LF_0LD1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RC_0RD0LE_1RE1RG_0LF1RF_0RD1LA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6727_23 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LC1LD_1RE1LA_0RB1RE_0LG---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_1RC1RD_1LE1RA_0LB1LE_0RG---_1LA1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6727_24 : ~halts (TM_from_str "1RB0LE_0RC0RA_1RD0RE_1LA0RF_0LD0RG_1LE---_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1LD0LE_1RA0LF_0RD0LG_1RE---_1LE1RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
