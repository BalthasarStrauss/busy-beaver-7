(* CTL7D_155.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 155) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_155_00 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RD1LB_1RA0RE_1LE0LF_1RG0LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1LD1RB_1LA0LE_1RE0RF_1LG0RB_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_155_01 : ~halts (TM_from_str "1RB1RC_1LC0RG_0LF0LD_0RE0LF_1RD0RG_0LD1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LG_0RF0RD_0LE0RF_1LD0LG_0RD1RC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_155_02 : ~halts (TM_from_str "1RB1RC_1LC1LA_0RA0LD_1LB0LE_1RF1LF_0RG---_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RA_0LA0RD_1RB0RE_1LF1RF_0LG---_0LC1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_155_03 : ~halts (TM_from_str "1RB1RC_1LC1LA_0RA0LD_1LB0LE_1RF1LF_0RG---_0RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RA_0LA0RD_1RB0RE_1LF1RF_0LG---_0LC1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_155_04 : ~halts (TM_from_str "1RB1RC_1LC1LD_1LE0LD_0LB0RF_0RA0LG_1RA0RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RD_1RE0RD_0RB0LF_0LA0RG_1LA0LB_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_155_05 : ~halts (TM_from_str "1RB1RC_1LC1LE_1RD0LB_---1RE_0RF0RG_0LF0LG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RE_1LD0RB_---1LE_0LF0LG_0RF0RG_0LA1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_155_06 : ~halts (TM_from_str "1RB1RC_1LC1RA_1RF0LD_0RE1LG_1LB1LC_---0RA_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1LF0RD_0LE1RG_1RB1RC_---0LA_0RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_155_07 : ~halts (TM_from_str "1RB1RC_1LC1RA_1RF0LD_1RE1LG_1LE1LC_---0RA_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LA_1LF0RD_1LE1RG_1RE1RC_---0LA_0RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_155_08 : ~halts (TM_from_str "1RB1RC_1LC1RE_1LD0LD_1RC1LE_1RF0LA_---1RG_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1RD0RD_1LC1RE_1LF0RA_---1LG_0RG0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_155_09 : ~halts (TM_from_str "1RB1RC_1LC1RE_1LD0LD_1RD1LE_1RF0LA_---1RG_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1RD0RD_1LD1RE_1LF0RA_---1LG_0RG0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_155_10 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RA0LD_1LA1LF_0RB0LA_---0LG_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1LA0RD_1RA1RF_0LB0RA_---0RG_1LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_155_11 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RF0LD_0LE0LB_1LC1RG_0RA1RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1LF0RD_0RE0RB_1RC1LG_0LA1LC_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_155_12 : ~halts (TM_from_str "1RB1RC_1LC1RF_0RF0RD_0LD1LE_0LC0LG_1RA---_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_0LF0LD_0RD1RE_0RC0RG_1LA---_0RC1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_155_13 : ~halts (TM_from_str "1RB1RC_1LC1RG_0RF0LD_1LE0LA_0LB0RB_0RA1LF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_0LF0RD_1RE0RA_0RB0LB_0LA1RF_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_155_14 : ~halts (TM_from_str "1RB1RC_1RC---_0LD1RE_1LE1LD_0RF0LA_0RD1RG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_0RD1LE_1RE1RD_0LF0RA_0LD1LG_0LA0RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_155_15 : ~halts (TM_from_str "1RB1RC_1RC0LD_1LD0RF_0LG0LE_0RB0LB_1RG---_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RD_1RD0LF_0RG0RE_0LB0RB_1LG---_1LB0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_155_16 : ~halts (TM_from_str "1RB1RC_1RC0LE_0RD0RF_1LE0LF_1LB1LC_0RA1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RE_0LD0LF_1RE0RF_1RB1RC_0LA1RG_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_155_17 : ~halts (TM_from_str "1RB1RC_1RC0LG_1LD0RA_---1LE_1LF0LB_0LA1LC_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RG_1RD0LA_---1RE_1RF0RB_0RA1RC_1RE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_155_18 : ~halts (TM_from_str "1RB1RC_1RC1LD_1LB0RE_1RE0LA_0RA1RF_1LG0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RD_1RB0LE_1LE0RA_0LA1LF_1RG0RB_---0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_155_19 : ~halts (TM_from_str "1RB1RC_1RC1LG_1RD0RA_1RE1RG_1LF0LG_---0LB_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RG_1LD0LA_1LE1LG_1RF0RG_---0RB_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_155_20 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD1RF_1RC0LE_1LB0LD_0RA1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD1LF_1LC0RE_1RB0RD_0LA1LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_155_21 : ~halts (TM_from_str "1RB1RC_1RC1RF_1RD0RG_0RE0RA_1LF---_1LC0LD_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LF_1LD0LG_0LE0LA_1RF---_1RC0RD_1LC0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_155_22 : ~halts (TM_from_str "1RB1RC_1RC1RG_1RD0RD_1LE0LF_0LE0LD_1LA0RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LG_1LD0LD_1RE0RF_0RE0RD_1RA0LF_0LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_155_23 : ~halts (TM_from_str "1RB1RD_0LC---_1LD1RC_0RG0LE_1LF0LA_0LC0RC_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC---_1RD1LC_0LG0RE_1RF0RA_0RC0LC_0LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_155_24 : ~halts (TM_from_str "1RB1RD_0LC0LB_0LE1LD_1LB0RF_1RE1RF_0RA0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0RB_0RE1RD_1RB0LF_1LE1LF_0LA0LG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
