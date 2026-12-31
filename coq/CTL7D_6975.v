(* CTL7D_6975.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6975) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6975_00 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RF_1LE1RG_1LF0LE_0LA0RB_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD0LF_1RE1LG_1RF0RE_0RA0LB_1LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6975_01 : ~halts (TM_from_str "1RB---_0RC0RB_1LC0LD_0LE1LG_0LF1RE_1RF1LD_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RC0RD_0RE1RG_0RF1LE_1LF1RD_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6975_02 : ~halts (TM_from_str "1RB---_1LB1RC_0LF0RD_0RE0RC_1RC1RF_1RA1LG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_0RF0LD_0LE0LC_1LC1LF_1LA1RG_0RC0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6975_03 : ~halts (TM_from_str "1RB---_1LC0LC_1LA1RD_0RD0RE_1LF1LG_0LF1RE_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1RA1LD_0LD0LE_1RF1RG_0RF1LE_0LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6975_04 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_1LD0RB_0LF0RC_0RC1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_1RD0LB_0RF0LC_0LC1RG_0RA0RG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6975_05 : ~halts (TM_from_str "1RB---_1LC1RD_0RD1RC_1LE0RB_0LE0LF_1RE1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LD1LC_1RE0LB_0RE0RF_1LE1RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6975_06 : ~halts (TM_from_str "1RB0LA_0RC1LA_1RD1RG_0RE0RB_1LE1RF_---1LB_1RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RA_1LD1LG_0LE0LB_1RE1LF_---1RB_1LC1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6975_07 : ~halts (TM_from_str "1RB0LA_0RC1RB_0RD0LE_1LD1LE_0LF0LG_0RA1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_0LD0RE_1RD1RE_0RF0RG_0LA1RF_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6975_08 : ~halts (TM_from_str "1RB0LA_1LB0LC_0RD1LA_1LC0LE_0LF0LC_1RG---_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_0LD1RA_1RC0RE_0RF0RC_1LG---_0LG1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6975_09 : ~halts (TM_from_str "1RB0LA_1LC0LD_0LF1LD_0RE1LA_1LD0LC_1RG---_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_0RF1RD_0LE1RA_1RD0RC_1LG---_0LG1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6975_10 : ~halts (TM_from_str "1RB0LA_1LC0LE_0LD0RD_1LA1LE_0LF0RC_1RG---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0RD0LD_1RA1RE_0RF0LC_1LG---_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6975_11 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LD0LC_0RB---_1RF1LA_0RF1RG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1RD0RC_0LB---_1LF1RA_0LF1LG_1RE0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6975_12 : ~halts (TM_from_str "1RB0LA_1LC0LF_0RE1LD_1RE---_1RG0RB_1RD1LA_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_0LE1RD_1LE---_1LG0LB_1LD1RA_1RG0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6975_13 : ~halts (TM_from_str "1RB0LA_1LC0RF_1LG0RD_0RB0LE_1LA0RA_0RC---_1RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_1RG0LD_0LB0RE_1RA0LA_0LC---_1LG1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6975_14 : ~halts (TM_from_str "1RB0LA_1LC1LF_1LA0LD_1RE---_0RE0RB_1RG0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RF_1RA0RD_1LE---_0LE0LB_1LG0LG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6975_15 : ~halts (TM_from_str "1RB0LA_1LC1LG_1LA0LD_0LE---_1RF0LC_0RF0RB_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RG_1RA0RD_0RE---_1LF0RC_0LF0LB_1LE0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6975_16 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RE0LD_0LC1LF_1RF0RF_0RA1RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1LE0RD_0RC1RF_1LF0LF_0LA1LG_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6975_17 : ~halts (TM_from_str "1RB0LC_0RC1LF_0LD0RD_1LE0LG_0RF0RB_1LC1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RF_0RD0LD_1RE0RG_0LF0LB_1RC1LA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6975_18 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD1RE_0LA0LB_0RA1RC_0LF0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LF_1RD1LE_0RA0RB_0LA1LC_0RF0LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6975_19 : ~halts (TM_from_str "1RB0LC_1LC0LG_0LA0LD_1RE0LB_0RF1LC_0RB0RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RG_0RA0RD_1LE0RB_0LF1RC_0LB0LD_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6975_20 : ~halts (TM_from_str "1RB0LD_1RC0RB_1RD1RG_0RE1LE_1LF0LF_0LA1RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1LD1LG_0LE1RE_1RF0RF_0RA1LA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6975_21 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1LF_1LB1LE_0LD1LC_---0RG_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA1RF_1RB1RE_0RD1RC_---0LG_0LA1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6975_22 : ~halts (TM_from_str "1RB0LD_1RC1LE_1RD0RB_1LA0RC_0LF0LA_0LG1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1LD0LB_1RA0LC_0RF0RA_0RG1RF_---1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6975_23 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0LF_0LE1LG_1RA0RB_1LC1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD0RF_0RE1RG_1LA0LB_1RC1RF_---0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6975_24 : ~halts (TM_from_str "1RB0LE_0RC0RB_0RD0LA_1RE0RD_1LF0LG_1LA0LE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_0LD0RA_1LE0LD_1RF0RG_1RA0RE_---1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
