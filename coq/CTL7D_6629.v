(* CTL7D_6629.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6629) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6629_00 : ~halts (TM_from_str "1RB0RG_1RC0RE_1RD0RE_1LE0LF_0RA0LF_1RA0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_1LD0LE_1RE0RF_0LA0RF_1LA0RD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6629_01 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LD_0LE1LC_1RF1LA_1RA1RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0RD_0RE1RC_1LF1RA_1LA1LB_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6629_02 : ~halts (TM_from_str "1RB0RG_1RC1RG_0LD0LE_1RA1RE_1LC0RF_0RC---_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LG_0RD0RE_1LA1LE_1RC0LF_0LC---_0LD0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6629_03 : ~halts (TM_from_str "1RB1LB_0LC1LD_0RA1LC_0RE1RD_1RF1RG_0RG---_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RD_0LA1RC_0LE1LD_1LF1LG_0LG---_1LB0LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6629_04 : ~halts (TM_from_str "1RB1LB_0RC0LG_1LD1LC_0RE0LC_---1RF_1RG0RD_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RG_1RD1RC_0LE0RC_---1LF_1LG0LD_1RA0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6629_05 : ~halts (TM_from_str "1RB1LB_1LC0LD_---1RB_1LG0RE_1LF0RD_0LD0LA_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RD_---1LB_1RG0LE_1RF0LD_0RD0RA_1LE0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6629_06 : ~halts (TM_from_str "1RB1LC_1LC0LF_1RD1LB_1RB0RE_0LC0RA_1LG1RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RF_1LD1RB_1LB0LE_0RC0LA_1RG1LE_---1LD") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6629_07 : ~halts (TM_from_str "1RB1LD_1LC0LB_0RD0LB_1RD1RE_0RF---_1RG0RF_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RB_0LD0RB_1LD1LE_0LF---_1LG0LF_0LA0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6629_08 : ~halts (TM_from_str "1RB1LE_0RC1RG_1RD0RG_0LE---_1LA1LF_0LA0LF_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1LD0LG_0RE---_1RA1RF_0RA0RF_0LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6629_09 : ~halts (TM_from_str "1RB1LF_0LC1LB_1LG0RD_1LE0RC_1RA0LA_---0RB_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1RB_1RG0LD_1RE0LC_1LA0RA_---0LB_1LD0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6629_10 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD1RE_0RE---_1RF0LF_0LG1RB_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD1LE_0LE---_1LF0RF_0RG1LB_0LA1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6629_11 : ~halts (TM_from_str "1RB1LF_1RC0RE_0LD1LC_1RA0LC_1LD1RE_1RE0RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_0RD1RC_1LA0RC_1RD1LE_1LE0LG_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6629_12 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD1LA_1RE0LC_1LC0RE_0LE0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1LD1RA_1LE0RC_1RC0LE_0RE0RE_1LD---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6629_13 : ~halts (TM_from_str "1RB1LG_1LC0LA_0RG0LD_1LE0RF_1RF0LE_1LB0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_0LG0RD_1RE0LF_1LF0RE_1RB0LD_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6629_14 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LD0RC_1RE1LA_1RC0LD_1RE---_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RD0LC_1LE1RA_1LC0RD_1LE---_1LA0RC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6629_15 : ~halts (TM_from_str "1RB1RA_0RC0RG_1RD---_1LE1LD_0RF0LD_0LD1RA_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1LD---_1RE1RD_0LF0RD_0RD1LA_1LF1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6629_16 : ~halts (TM_from_str "1RB1RA_1LC0LF_0LD1LD_1RE0LB_1LC0RA_0LG1RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_0RD1RD_1LE0RB_1RC0LA_0RG1LD_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6629_17 : ~halts (TM_from_str "1RB1RA_1LC0RF_0LE0RD_0RA1LB_1LA1LG_1RD0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0RE0LD_0LA1RB_1RA1RG_1LD0RD_1RD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6629_18 : ~halts (TM_from_str "1RB1RA_1RC0LC_1LD0LF_1LE0LE_0RA1LD_0RG0RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RC_1RD0RF_1RE0RE_0LA1RD_0LG0LF_1LD---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6629_19 : ~halts (TM_from_str "1RB1RB_1LC0RC_1LE1RD_1RG0RB_1LG0LF_1LE---_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LC_1RE1LD_1LG0LB_1RG0RF_1RE---_0LA1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6629_20 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LE1LD_0LE---_1LF1LB_1LA0LB_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LG_0RE1RD_0RE---_1RF1RB_1RA0RB_1LE1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6629_21 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0LG_0LE1LG_0LF1LE_0RG1LE_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0RG_0RE1RG_0RF1RE_0LG1RE_0LA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6629_22 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RA_0LE1LG_0RF1LE_1LB1LD_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LA_0RE1RG_0LF1RE_1RB1RD_1RA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6629_23 : ~halts (TM_from_str "1RB1RC_0RC0RD_0LD0LC_1LE0RE_1RA1LF_1LG1LB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LD_0RD0RC_1RE0LE_1LA1RF_1RG1RB_0RE---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6629_24 : ~halts (TM_from_str "1RB1RC_0RC1RF_1RD0RA_0LE1RG_1LB1LE_---0LE_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LF_1LD0LA_0RE1LG_1RB1RE_---0RE_0LA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
