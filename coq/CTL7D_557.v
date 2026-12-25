(* CTL7D_557.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 557) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_557_00 : ~halts (TM_from_str "1RB0RC_0LC0LE_1LB0LD_0LE1LG_1RF1LE_1RA1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RE_1RB0RD_0RE1RG_1LF1RE_1LA1LF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_557_01 : ~halts (TM_from_str "1RB0RC_0LC0LF_0RG1RD_1RE1RA_1LE1LB_0LB1RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RF_0LG1LD_1LE1LA_1RE1RB_0RB1LE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_557_02 : ~halts (TM_from_str "1RB0RC_0LC0LG_0LE1LD_1LB0LD_0RF---_1RA0RF_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RG_0RE1RD_1RB0RD_0LF---_1LA0LF_0RD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_557_03 : ~halts (TM_from_str "1RB0RC_0LC0LG_1RE1LD_1RA1LB_0RD1RF_0RB0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RG_1LE1RD_1LA1RB_0LD1LF_0LB0LD_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_557_04 : ~halts (TM_from_str "1RB0RC_0LC0LG_1RE1LD_1RA1LB_1LE1RF_0RB0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0RG_1LE1RD_1LA1RB_1RE1LF_0LB0LD_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_557_05 : ~halts (TM_from_str "1RB0RC_0LC0RA_0LD1LC_1RE0LE_1RF1LG_1LC1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LA_0RD1RC_1LE0RE_1LF1RG_1RC1RB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_557_06 : ~halts (TM_from_str "1RB0RC_0LC0RA_1LE1LD_1RA---_0LF1LE_1RB0LG_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LA_1RE1RD_1LA---_0RF1RE_1LB0RG_1LD0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_557_07 : ~halts (TM_from_str "1RB0RC_0LC0RA_1LE1RD_1LE---_0LG0LF_1LA1RE_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LA_1RE1LD_1RE---_0RG0RF_1RA1LE_0RA0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_557_08 : ~halts (TM_from_str "1RB0RC_0LC0RA_1RD1LC_---0RE_1RF1LG_0LG1RE_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LA_1LD1RC_---0LE_1LF1RG_0RG1LE_1LA1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_557_09 : ~halts (TM_from_str "1RB0RC_0LC0RA_1RE1LD_1LC0LG_---1RF_0RG1RB_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LA_1LE1RD_1RC0RG_---1LF_0LG1LB_1LF1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_557_10 : ~halts (TM_from_str "1RB0RC_0LC0RA_1RE1LD_1LC0LG_---1RF_1LE1RB_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LA_1LE1RD_1RC0RG_---1LF_1RE1LB_1LF1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_557_11 : ~halts (TM_from_str "1RB0RC_0LC0RA_1RE1LD_1LC0LG_---1RF_1RB0LE_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LA_1LE1RD_1RC0RG_---1LF_1LB0RE_1LA1RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_557_12 : ~halts (TM_from_str "1RB0RC_0LC0RA_1RF0LD_1LE1LG_1LA0LD_0RD0RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LA_1LF0RD_1RE1RG_1RA0RD_0LD0LB_1RE---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_557_13 : ~halts (TM_from_str "1RB0RC_0LC0RA_1RF1LD_0LE1RE_1LA1LC_---0RG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LA_1LF1RD_0RE1LE_1RA1RC_---0LG_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_557_14 : ~halts (TM_from_str "1RB0RC_0LC0RB_1RE0LD_1LC1RB_0RG1RF_0RE---_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LB_1LE0RD_1RC1LB_0LG1LF_0LE---_1RB1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_557_15 : ~halts (TM_from_str "1RB0RC_0LC0RC_1LE1RD_1LE---_0RG0LF_1LB0LA_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LC_1RE1LD_1RE---_0LG0RF_1RB0RA_1LF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_557_16 : ~halts (TM_from_str "1RB0RC_0LC0RC_1RA1LD_0RA0LE_0LF---_0LD0LG_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LC_1LA1RD_0LA0RE_0RF---_0RD0RG_0RA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_557_17 : ~halts (TM_from_str "1RB0RC_0LC0RD_0RG1LA_1LE1RA_1LF1LA_0RD0LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LD_0LG1RA_1RE1LA_1RF1RA_0LD0RE_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_557_18 : ~halts (TM_from_str "1RB0RC_0LC0RD_1LG0LD_1LE0RC_1RF1LG_---1RA_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LD_1RG0RD_1RE0LC_1LF1RG_---1LA_0RD0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_557_19 : ~halts (TM_from_str "1RB0RC_0LC0RD_1LG0LD_1RE1LB_1LF---_1RA1RF_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LD_1RG0RD_1LE1RB_1RF---_1LA1LF_0RA0RF") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_557_20 : ~halts (TM_from_str "1RB0RC_0LC0RD_1LG0LD_1RE1LB_1LF---_1RA1RF_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LD_1RG0RD_1LE1RB_1RF---_1LA1LF_0RA1LA") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_557_21 : ~halts (TM_from_str "1RB0RC_0LC0RD_1LG0LD_1RE1LB_1LF---_1RA1RF_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LD_1RG0RD_1LE1RB_1RF---_1LA1LF_0RA1LG") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_557_22 : ~halts (TM_from_str "1RB0RC_0LC0RD_1LG0LD_1RE1LB_1RF---_1RA1LA_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LD_1RG0RD_1LE1RB_1LF---_1LA1RA_0RA1LG") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_557_23 : ~halts (TM_from_str "1RB0RC_0LC0RD_1LG0LD_1RE1LB_1RF---_1RA1RF_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LD_1RG0RD_1LE1RB_1LF---_1LA1LF_0RA0RF") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_557_24 : ~halts (TM_from_str "1RB0RC_0LC0RD_1LG0LD_1RE1LB_1RF---_1RA1RF_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LD_1RG0RD_1LE1RB_1LF---_1LA1LF_0RA1LA") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
