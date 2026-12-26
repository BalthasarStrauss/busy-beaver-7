(* CTL7D_1491.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1491) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1491_00 : ~halts (TM_from_str "1RB1RC_1RC0RA_0RD0LF_1LE0LE_1LA0RD_---1LG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LA_0LD0RF_1RE0RE_1RA0LD_---1RG_1RE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1491_01 : ~halts (TM_from_str "1RB1RC_1RC0RA_1LD0RF_1LE0LE_1RB0LD_0RD0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LA_1RD0LF_1RE0RE_1LB0RD_0LD0LG_0LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1491_02 : ~halts (TM_from_str "1RB1RC_1RC0RA_1LD0RF_1LE0LE_1RB0LD_0RD0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LA_1RD0LF_1RE0RE_1LB0RD_0LD0LG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1491_03 : ~halts (TM_from_str "1RB1RC_1RC0RA_1LD1LE_---1LE_1LG0LF_1LA1LC_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LA_1RD1RE_---1RE_1RG0RF_1RA1RC_1RF1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1491_04 : ~halts (TM_from_str "1RB1RC_1RC0RA_1LD1RA_0LE0LD_1LF0RE_0LG---_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LA_1RD1LA_0RE0RD_1RF0LE_0RG---_1RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1491_05 : ~halts (TM_from_str "1RB1RC_1RC0RA_1LD1RB_0LF1LE_1LD0LD_1RA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LA_1RD1LB_0RF1RE_1RD0RD_1LA0RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1491_06 : ~halts (TM_from_str "1RB1RC_1RC0RA_1LD1RD_1RE1LA_1LF1LG_1RC0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LA_1RD1LD_1LE1RA_1RF1RG_1LC0RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1491_07 : ~halts (TM_from_str "1RB1RC_1RC0RA_1LD1RE_0LG0LC_1LF0RF_---0LB_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LA_1RD1LE_0RG0RC_1RF0LF_---0RB_1RA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1491_08 : ~halts (TM_from_str "1RB1RC_1RC0RA_1RD0LD_1LE1LF_---1LA_0LG0LC_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LA_1LD0RD_1RE1RF_---1RA_0RG0RC_0LA1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1491_09 : ~halts (TM_from_str "1RB1RC_1RC0RA_1RD0LD_1LE1LF_---1LA_0LG0LC_0RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LA_1LD0RD_1RE1RF_---1RA_0RG0RC_0LG1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1491_10 : ~halts (TM_from_str "1RB1RC_1RC0RA_1RD0LD_1LE1LF_0RG1LA_0LE0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LA_1LD0RD_1RE1RF_0LG1RA_0RE0RC_1LB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1491_11 : ~halts (TM_from_str "1RB1RC_1RC0RA_1RD0LE_0LE0RB_0LF1LC_---0LG_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LA_1LD0RE_0RE0LB_0RF1RC_---0RG_1LB1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1491_12 : ~halts (TM_from_str "1RB1RC_1RC0RA_1RD0LE_1LA0RB_0LF1LC_---0LG_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LA_1LD0RE_1RA0LB_0RF1RC_---0RG_1LB1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1491_13 : ~halts (TM_from_str "1RB1RC_1RC0RA_1RD0LE_1LC0RE_0RG1LF_0LC0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LA_1LD0RE_1RC0LE_0LG1RF_0RC0LE_1RA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1491_14 : ~halts (TM_from_str "1RB1RC_1RC0RA_1RD0LE_1LC0RE_1RG1LF_0LC0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LA_1LD0RE_1RC0LE_1LG1RF_0RC0RC_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1491_15 : ~halts (TM_from_str "1RB1RC_1RC0RA_1RD0LF_1LE0LC_0RD1LA_---1LG_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LA_1LD0RF_1RE0RC_0LD1RA_---1RG_0RE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1491_16 : ~halts (TM_from_str "1RB1RC_1RC0RA_1RD0LF_1LE0LC_1RD1LA_---1LG_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LA_1LD0RF_1RE0RC_1LD1RA_---1RG_0RE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1491_17 : ~halts (TM_from_str "1RB1RC_1RC0RB_0RD0RG_1LE1LD_1LF0RF_0LA0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LB_0LD0LG_1RE1RD_1RF0LF_0RA0RD_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1491_18 : ~halts (TM_from_str "1RB1RC_1RC0RB_1LD0RA_0LE0LC_0LA1LF_0LG---_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LB_1RD0LA_0RE0RC_0RA1RF_0RG---_1RC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1491_19 : ~halts (TM_from_str "1RB1RC_1RC0RC_1LD0RB_0LA0LE_0LF0RF_1LG0LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1RD0LB_0RA0RE_0RF0LF_1RG0RB_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1491_20 : ~halts (TM_from_str "1RB1RC_1RC0RC_1LD0RF_1RA0LE_0RC0LD_1RA0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1RD0LF_1LA0RE_0LC0RD_1LA0LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1491_21 : ~halts (TM_from_str "1RB1RC_1RC0RC_1LD0RF_1RA0LE_0RC0LD_1RA0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1RD0LF_1LA0RE_0LC0RD_1LA0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1491_22 : ~halts (TM_from_str "1RB1RC_1RC0RC_1LD0RF_1RA0LE_0RC0LD_1RA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1RD0LF_1LA0RE_0LC0RD_1LA1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1491_23 : ~halts (TM_from_str "1RB1RC_1RC0RC_1LD0RF_1RA0LE_1RB0LD_1RA0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1RD0LF_1LA0RE_1LB0RD_1LA0LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1491_24 : ~halts (TM_from_str "1RB1RC_1RC0RC_1LD1LE_1RF0LE_1LA0LB_---0RG_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1RD1RE_1LF0RE_1RA0RB_---0LG_1LA0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
