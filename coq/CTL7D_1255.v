(* CTL7D_1255.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1255) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1255_00 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0LF_1RE0LE_1LC0LA_1RA0LG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1LD0RF_1LE0RE_1RC0RA_1LA0RG_0RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1255_01 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0LF_1RE0LG_1LC0LA_1RA0LG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1LD0RF_1LE0RG_1RC0RA_1LA0RG_0RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1255_02 : ~halts (TM_from_str "1RB1LG_0RC---_1RD0LG_1RE0RF_1RF1RB_1LC0RG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1LD0RG_1LE0LF_1LF1LB_1RC0LG_0RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1255_03 : ~halts (TM_from_str "1RB1LG_0RC0LA_0LD0LA_1RE1LD_0RF0RC_1LA1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_0RD0RA_1LE1RD_0LF0LC_1RA1LF_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1255_04 : ~halts (TM_from_str "1RB1LG_0RC0LA_0LD1RB_1RE0RD_1LF1RC_0LA0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_0RD1LB_1LE0LD_1RF1LC_0RA0RE_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1255_05 : ~halts (TM_from_str "1RB1LG_0RC0LA_0LD1RB_1RE1LF_1RC1LA_---1LE_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_0RD1LB_1LE1RF_1LC1RA_---1RE_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1255_06 : ~halts (TM_from_str "1RB1LG_0RC0LA_0RD0LE_1RE0RA_1LF0RD_0LC1LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_0LD0RE_1LE0LA_1RF0LD_0RC1RB_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1255_07 : ~halts (TM_from_str "1RB1LG_0RC0LA_0RD0RB_1LE0RA_1LF0LF_0LA0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_0LD0LB_1RE0LA_1RF0RF_0RA0RG_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1255_08 : ~halts (TM_from_str "1RB1LG_0RC0LA_0RD0RB_1LE1LD_1LF0LF_0LA0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_0LD0LB_1RE1RD_1RF0RF_0RA0RG_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1255_09 : ~halts (TM_from_str "1RB1LG_0RC0LA_0RD1LF_1RE0LF_1LB0RA_1LD1LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_0LD1RF_1LE0RF_1RB0LA_1RD1RC_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1255_10 : ~halts (TM_from_str "1RB1LG_0RC0LA_1RD0LF_1RE1RC_1LC1RB_1LF1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_1LD0RF_1LE1LC_1RC1LB_1RF1RD_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1255_11 : ~halts (TM_from_str "1RB1LG_0RC0LA_1RD1LC_0LC0RE_1LD0LF_1RA---_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_1LD1RC_0RC0LE_1RD0RF_1LA---_1RF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1255_12 : ~halts (TM_from_str "1RB1LG_0RC0LA_1RD1LE_1RE0LB_1LF1RB_0LB1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_1LD1RE_1LE0RB_1RF1LB_0RB1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1255_13 : ~halts (TM_from_str "1RB1LG_0RC0LB_0RD1RF_1RE---_1LF0LA_1RF0RA_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RB_0LD1LF_1LE---_1RF0RA_1LF0LA_1RE0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1255_14 : ~halts (TM_from_str "1RB1LG_0RC0LB_1RD0RE_1LE0RB_0LF0LD_0LA1LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RB_1LD0LE_1RE0LB_0RF0RD_0RA1RF_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1255_15 : ~halts (TM_from_str "1RB1LG_0RC0LC_0RD0LA_1LE1RA_1LF---_1LB0RB_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RC_0LD0RA_1RE1LA_1RF---_1RB0LB_1LG0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1255_16 : ~halts (TM_from_str "1RB1LG_0RC0LC_0RD0LA_1LE1RA_1LF---_1LB1LF_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RC_0LD0RA_1RE1LA_1RF---_1RB1RF_1LG0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1255_17 : ~halts (TM_from_str "1RB1LG_0RC0LC_0RD0LA_1LE1RA_1RF---_1LB1LF_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RC_0LD0RA_1RE1LA_1LF---_1RB1RF_1LG0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1255_18 : ~halts (TM_from_str "1RB1LG_0RC0LC_1RD0LC_0RE---_0RF0LE_1RG1RB_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RC_1LD0RC_0LE---_0LF0RE_1LG1LB_1RA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1255_19 : ~halts (TM_from_str "1RB1LG_0RC0LC_1RD0LC_0RE---_0RF1RG_1LD1RB_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RC_1LD0RC_0LE---_0LF1LG_1RD1LB_1RA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1255_20 : ~halts (TM_from_str "1RB1LG_0RC0LC_1RD0LC_0RE---_0RF1RG_1RG1RB_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RC_1LD0RC_0LE---_0LF1LG_1LG1LB_1RA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1255_21 : ~halts (TM_from_str "1RB1LG_0RC0LD_0LD1RF_1LE1LD_---0LA_1RB1RF_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RD_0RD1LF_1RE1RD_---0RA_1LB1LF_0RE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1255_22 : ~halts (TM_from_str "1RB1LG_0RC0LD_0RD1RF_1LE1RF_1LA0LE_1RC0RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RD_0LD1LF_1RE1LF_1RA0RE_1LC0LB_---1RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1255_23 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LA0LF_1RF1RE_0RD0RC_1LC0LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RD_1RA0RF_1LF1LE_0LD0LC_1RC0RC_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1255_24 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LA1RF_0LA1LE_1LD0RD_---1RG_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RD_1RA1LF_0RA1RE_1RD0LD_---1LG_1LB0LF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
