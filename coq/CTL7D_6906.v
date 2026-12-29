(* CTL7D_6906.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6906) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6906_00 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RA1LD_1RB1RG_1RD1LC_0RD---_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1LA1RD_1LB1LG_1LD1RC_0LD---_0LE1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6906_01 : ~halts (TM_from_str "1RB0RF_1LC1LE_---0LD_1LA0LB_1RA1LE_1LG1RF_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_---0RD_1RA0RB_1LA1RE_1RG1LF_0RC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6906_02 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RA0LD_1LE1LA_1RC0LB_0RE1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1LA0RD_1RE1RA_1LC0RB_0LE1LG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6906_03 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RA0LD_1RA1LD_0RC---_0LG1RF_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1LA0RD_1LA1RD_0LC---_0RG1LF_1RA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6906_04 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_0RE0LD_1LB---_0RD0RG_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1LA0RD_0LE0RD_1RB---_0LD0LG_1RE1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6906_05 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1RC_1LF0RE_0LD0RC_1RG0LE_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD1LC_1RF0LE_0RD0LC_1LG0RE_1LE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6906_06 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LB0RE_1LB1RC_1RA0RD_1RG1RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_1RB0LE_1RB1LC_1LA0LD_1LG1LE_---1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6906_07 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RG_1LE0LE_1LA0LD_0RB---_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1LG_1RE0RE_1RA0RD_0LB---_1LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6906_08 : ~halts (TM_from_str "1RB0RF_1RC0RF_0LD0RD_0RA1LE_1LF0LE_0LD0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LF_0RD0LD_0LA1RE_1RF0RE_0RD0RG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6906_09 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD1LF_1LE0LB_1RA0LC_0LE0RD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1LD1RF_1RE0RB_1LA0RC_0RE0LD_1RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6906_10 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD0LE_---0LC_1RE1RF_1LC1RA_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD0RE_---0RC_1LE1LF_1RC1LA_0LC1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6906_11 : ~halts (TM_from_str "1RB0RF_1RC1RG_1LD1LE_1RA0LC_0RD0RG_0LG---_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1RD1RE_1LA0RC_0LD0LG_0RG---_1LD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6906_12 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD1LF_1LE0LB_1RA0LC_0LE0RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1LD1RF_1RE0RB_1LA0RC_0RE0LD_0RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6906_13 : ~halts (TM_from_str "1RB0RG_0LC0RC_0RG1LD_1LE0LF_1RF---_1LB0LF_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LC_0LG1RD_1RE0RF_1LF---_1RB0RF_1LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6906_14 : ~halts (TM_from_str "1RB0RG_0LC0RC_1RA0RD_1RE1LB_1LF1RD_1LB0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LC_1LA0LD_1LE1RB_1RF1LD_1RB0RF_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6906_15 : ~halts (TM_from_str "1RB0RG_0LC0RF_1LG0LD_0RE0LA_1LA---_0RC0RF_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LF_1RG0RD_0LE0RA_1RA---_0LC0LF_0RE1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6906_16 : ~halts (TM_from_str "1RB0RG_0LC1LA_---1LD_1LE1LD_1RF0LB_0RG1RF_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RA_---1RD_1RE1RD_1LF0RB_0LG1LF_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6906_17 : ~halts (TM_from_str "1RB0RG_0LC1LA_1LD1LC_1RE0LB_0RG1RF_---1RE_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RA_1RD1RC_1LE0RB_0LG1LF_---1LE_1RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6906_18 : ~halts (TM_from_str "1RB0RG_0LC1LA_1LD1LC_1RE0LB_0RG1RF_---1RE_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RA_1RD1RC_1LE0RB_0LG1LF_---1LE_1RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6906_19 : ~halts (TM_from_str "1RB0RG_0LC1LA_1LD1LC_1RE0LB_0RG1RF_---1RE_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RA_1RD1RC_1LE0RB_0LG1LF_---1LE_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6906_20 : ~halts (TM_from_str "1RB0RG_0LC1RE_0LD1LC_0RA0RB_1RF0RD_1RB0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LE_0RD1RC_0LA0LB_1LF0LD_1LB0RE_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6906_21 : ~halts (TM_from_str "1RB0RG_0LC1RE_1RD0LB_1LD1LE_1RC1RF_---0RA_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LE_1LD0RB_1RD1RE_1LC1LF_---0LA_0LD0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6906_22 : ~halts (TM_from_str "1RB0RG_0RC0RB_0RD0LA_1RE0RD_1LF0LC_1LA0LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LB_0LD0RA_1LE0LD_1RF0RC_1RA0RE_---0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6906_23 : ~halts (TM_from_str "1RB0RG_0RC0RE_0LD1LF_1LE0LD_0RF0LD_1LC1RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_0RD1RF_1RE0RD_0LF0RD_1RC1LA_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6906_24 : ~halts (TM_from_str "1RB0RG_0RC0RE_0LD1LF_1LE0LD_0RF0LD_1LC1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_0RD1RF_1RE0RD_0LF0RD_1RC1LA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
