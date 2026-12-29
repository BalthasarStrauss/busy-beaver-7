(* CTL7D_6533.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6533) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6533_00 : ~halts (TM_from_str "1RB0LD_1LC1RG_0RC0RA_1LE0RF_0LF0LB_1RA0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LG_0LC0LA_1RE0LF_0RF0RB_1LA0RA_0LD---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6533_01 : ~halts (TM_from_str "1RB0LD_1RC1LB_0LA0RF_1LE1LD_1RF1LG_---0RA_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RB_0RA0LF_1RE1RD_1LF1RG_---0LA_1LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6533_02 : ~halts (TM_from_str "1RB0LE_0LC1LE_0RD1LC_0RE1LB_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RE_0LD1RC_0LE1RB_0LF1LE_1LG1LA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6533_03 : ~halts (TM_from_str "1RB0LE_0LC1RD_0RE0RD_1LA0RF_1LG1LD_0LB0RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LD_0LE0LD_1RA0LF_1RG1RD_0RB0LB_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6533_04 : ~halts (TM_from_str "1RB0LE_0LC1RE_0LD1LC_0RA0LC_1RD0RF_1RG0RD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LE_0RD1RC_0LA0RC_1LD0LF_1LG0LD_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6533_05 : ~halts (TM_from_str "1RB0LE_0LC1RE_0RD1LC_1RB1LB_0RF1RE_1RG1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LE_0LD1RC_1LB1RB_0LF1LE_1LG1LA_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6533_06 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD0LC_1LA0RG_0RD1LF_---0LG_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD0RC_1RA0LG_0LD1RF_---0RG_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6533_07 : ~halts (TM_from_str "1RB0LE_1LC0LC_1RD0LB_1RA1LD_1RD1RF_0RE0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RC_1LD0RB_1LA1RD_1LD1LF_0LE0LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6533_08 : ~halts (TM_from_str "1RB0LE_1RC0LE_1LD0RF_1LE1RE_0LA0RD_1RG---_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RE_1RD0LF_1RE1LE_0RA0LD_1LG---_1LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6533_09 : ~halts (TM_from_str "1RB0LF_1LC0RG_---1LD_1LE0LB_1LF1LD_1RG0LG_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_---1RD_1RE0RB_1RF1RD_1LG0RG_1LB0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6533_10 : ~halts (TM_from_str "1RB0LF_1RC0LB_1LD0RC_0LA0LE_---1LD_1RG1LF_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RB_1RD0LC_0RA0RE_---1RD_1LG1RF_0LA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6533_11 : ~halts (TM_from_str "1RB0LF_1RC1RD_0RD0RA_0LE1RF_1LD0RF_0LA0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LD_0LD0LA_0RE1LF_1RD0LF_0RA0LG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6533_12 : ~halts (TM_from_str "1RB0LG_0LB1RC_1RD1RF_0RE0RA_1LF1RG_0LA---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RB1LC_1LD1LF_0LE0LA_1RF1LG_0RA---_0RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6533_13 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RD0LC_1LE0RB_0LB0RF_1LA0LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1LD0RC_1RE0LB_0RB0LF_1RA0RF_---0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6533_14 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0RE_1LC0LA_1RF0LF_1LE0LG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD0LE_1RC0RA_1LF0RF_1RE0RG_1LD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6533_15 : ~halts (TM_from_str "1RB0RB_1RC1LF_0LD0RF_0LE1LD_0RF1LD_1RG0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RF_0RD0LF_0RE1RD_0LF1RD_1LG0RA_---0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6533_16 : ~halts (TM_from_str "1RB0RC_1LC1LB_1RE0LD_1LA0LB_1RG0RF_1RF1RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RB_1LE0RD_1RA0RB_1LG0LF_1LF1LE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6533_17 : ~halts (TM_from_str "1RB0RC_1LC1RF_0RG1LD_0LE1LE_1RA1LB_---0RG_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_0LG1RD_0RE1RE_1LA1RB_---0LG_0RD0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6533_18 : ~halts (TM_from_str "1RB0RC_1RC1RG_1LA0LD_1LE0RF_1LB0LE_1RB---_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LG_1RA0RD_1RE0LF_1RB0RE_1LB---_0LD1RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6533_19 : ~halts (TM_from_str "1RB0RD_0RC0RA_1RD0RE_1LE0LB_0LG0LF_1RG---_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LA_1LD0LE_1RE0RB_0RG0RF_1LG---_0RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6533_20 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LD1LB_1RE0RF_---0RA_0LC1LB_0RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_1RD1RB_1LE0LF_---0LA_0RC1RB_0LD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6533_21 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LD0LB_1LA0LB_0RF0RG_1RD0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_0RD0RB_1RA0RB_0LF0LG_1LD0LA_1LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6533_22 : ~halts (TM_from_str "1RB0RE_0LC0LF_1LE1LD_0LB1RD_1RF---_1LB1RG_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RF_1RE1RD_0RB1LD_1LF---_1RB1LG_0LA1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6533_23 : ~halts (TM_from_str "1RB0RE_1LC0LA_1RD0LB_0RA1RD_1RF1RB_0LC1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_1LD0RB_0LA1LD_1LF1LB_0RC1LG_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6533_24 : ~halts (TM_from_str "1RB0RE_1LC0LC_1LG1LD_1LE1LC_1RF1RB_1LA0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RC_1RG1RD_1RE1RC_1LF1LB_1RA0LB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
