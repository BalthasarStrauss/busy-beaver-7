(* CTL7D_3832.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3832) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3832_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_---1LD_1RC1LE_0LF0LG_1LA1RB_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_---1RD_1LC1RE_0RF0RG_1RA1LB_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3832_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0LE0LF_1RC0RD_1LA0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0RE0RF_1LC0LD_1RA0RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3832_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0RB0LE_0LG0LF_0LC0RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0LB0RE_0RG0RF_0RC0LF_---1LB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3832_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_1LE0LF_1LF1RE_1LA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_1RE0RF_1RF1LE_1RA0RG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3832_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_1RE0LF_---1LD_1LG0LE_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_1LE0RF_---1RD_1RG0RE_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3832_05 : ~halts (TM_from_str "1RB1LA_1LC1RE_1RE0LD_1RA0LF_0LA0RC_0LG0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1LE0RD_1LA0RF_0RA0LC_0RG0RC_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3832_06 : ~halts (TM_from_str "1RB1LA_1RC0LE_0RD0RC_1LE1RD_1RF0LA_---1RG_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_0LD0LC_1RE1LD_1LF0RA_---1LG_1RA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3832_07 : ~halts (TM_from_str "1RB1LA_1RC0LF_0RD0LB_0RE0RB_1LB---_1LG1LB_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RF_0LD0RB_0LE0LB_1RB---_1RG1RB_1LG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3832_08 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1LC_1RB1RE_1LA1LF_---0LG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1RC_1LB1LE_1RA1RF_---0RG_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3832_09 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD0RF_1RE0LA_1LB1LC_1RG1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD0LF_1LE0RA_1RB1RC_1LG1RF_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3832_10 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA0RG_---1LE_0LF0LF_1LG0LD_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RA0LG_---1RE_0RF0RF_1RG0RD_1LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3832_11 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LC0RB_1RE1LG_---0RF_1LF0RD_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RC0LB_1LE1RG_---0LF_1RF0LD_1LD0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3832_12 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD1RE_1RF0LA_0LE0RD_---1RG_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD1LE_1LF0RA_0RE0LD_---1LG_1LB1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3832_13 : ~halts (TM_from_str "1RB1LB_0LC0LA_0RF1LD_1RE1LA_---1LF_1RG1RF_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_0LF1RD_1LE1RA_---1RF_1LG1LF_0RA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3832_14 : ~halts (TM_from_str "1RB1LB_0LC0LA_1RD0LC_1RE1LF_1LB1RF_0LD1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_1LD0RC_1LE1RF_1RB1LF_0RD1LG_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3832_15 : ~halts (TM_from_str "1RB1LB_0RC0LC_1LD0RG_1LE---_0LA0RF_1LC0LF_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RC_1RD0LG_1RE---_0RA0LF_1RC0RF_0LE1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3832_16 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LA1RG_0RG1LE_0LG0LF_0LC---_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1RA1LG_0LG1RE_0RG0RF_0RC---_1LC0LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3832_17 : ~halts (TM_from_str "1RB1LB_0RC0LE_1LD0RA_1LE---_0LF0LD_1LG0LC_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RE_1RD0LA_1RE---_0RF0RD_1RG0RC_1LG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3832_18 : ~halts (TM_from_str "1RB1LB_0RC1RD_1LD0LE_1LA0RF_0LC0RA_0RG1RB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LD_1RD0RE_1RA0LF_0RC0LA_0LG1LB_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3832_19 : ~halts (TM_from_str "1RB1LB_1LA1LC_1LF1LD_1LE0LE_0RB0LB_0RG---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA1RC_1RF1RD_1RE0RE_0LB0RB_0LG---_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3832_20 : ~halts (TM_from_str "1RB1LB_1LC0LB_---1LD_1RE0LA_1RA0RF_1RG1RG_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RB_---1RD_1LE0RA_1LA0LF_1LG1LG_0LD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3832_21 : ~halts (TM_from_str "1RB1LB_1LC1RF_1RE1LD_0RA0LF_---0RF_1LG0RB_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LF_1LE1RD_0LA0RF_---0LF_1RG0LB_0RC0RD") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3832_22 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD1RF_1RE0LE_1LA1LB_0RB1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_0LD1LF_1LE0RE_1RA1RB_0LB1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3832_23 : ~halts (TM_from_str "1RB1LB_1RC0LB_0LA0RD_1RE0RF_1LB0RE_1RA0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RB_0RA0LD_1LE0LF_1RB0LE_1LA0LG_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3832_24 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD0RA_1LB1LD_1LD0LF_1LG0LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD0LA_1RB1RD_1RD0RF_1RG0RA_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
