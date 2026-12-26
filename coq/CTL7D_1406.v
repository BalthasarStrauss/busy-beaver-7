(* CTL7D_1406.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1406) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1406_00 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RF1RE_1LF1RE_---1RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LF1LE_1RF1LE_---1LG_0LA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1406_01 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RG1RE_0LE1RF_0RB1RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LG1LE_0RE1LF_0LB1LE_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1406_02 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_1RF1RE_0RB1RE_---0LG_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_1LF1LE_0LB1LE_---0RG_1LC0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1406_03 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0RE_0RF1RE_0RB1LB_0LG1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0LE_0LF1LE_0LB1RB_0RG1LF_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1406_04 : ~halts (TM_from_str "1RB1LC_0LA1RE_0LD0LG_1LA1LD_1RF1RB_---0RA_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_0RD0RG_1RA1RD_1LF1LB_---0LA_0LB0LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1406_05 : ~halts (TM_from_str "1RB1LC_0LA1RF_1LD0LB_1LE0RD_1LA---_0LD0RG_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LF_1RD0RB_1RE0LD_1RA---_0RD0LG_0LF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1406_06 : ~halts (TM_from_str "1RB1LC_0LC0RD_1LG1LD_0RE1LA_0LG0RF_1LA0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_1RG1RD_0LE1RA_0RG0LF_1RA0RC_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1406_07 : ~halts (TM_from_str "1RB1LC_0LC1LB_1RE0LD_1LA0LG_0LF0RF_0RA1LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RB_1LE0RD_1RA0RG_0RF0LF_0LA1RC_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1406_08 : ~halts (TM_from_str "1RB1LC_0LC1RE_0LG0RD_1LE0LF_1LA0RE_1LD0LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LE_0RG0LD_1RE0RF_1RA0LE_1RD0RA_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1406_09 : ~halts (TM_from_str "1RB1LC_0RC0LA_1RD0RF_1RE1LB_1LF1RA_1RG1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RA_1LD0LF_1LE1RB_1RF1LA_1LG1RE_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1406_10 : ~halts (TM_from_str "1RB1LC_0RC0LF_1LD1RF_1LE1LE_1LA0LD_0RG1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RF_1RD1LF_1RE1RE_1RA0RD_0LG1LA_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1406_11 : ~halts (TM_from_str "1RB1LC_0RC0RA_0LD0RA_1LA1LE_0LF---_0RG0LG_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LA_0RD0LA_1RA1RE_0RF---_0LG0RG_1RB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1406_12 : ~halts (TM_from_str "1RB1LC_0RC0RD_1RD1LF_1RE0LD_0LF0RC_1LG1LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LD_1LD1RF_1LE0RD_0RF0LC_1RG1RA_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1406_13 : ~halts (TM_from_str "1RB1LC_0RC0RE_0LD1LG_1LA0RA_1RD1RF_1LD0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LE_0RD1RG_1RA0LA_1LD1LF_1RD0LD_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1406_14 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1RB_0LE0LC_1RA0LD_1RG---_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1LB_0RE0RC_1LA0RD_1LG---_0RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1406_15 : ~halts (TM_from_str "1RB1LC_0RC0RF_1RD0LF_1RE0RA_1LC---_1LC0RG_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1LD0RF_1LE0LA_1RC---_1RC0LG_0RD0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1406_16 : ~halts (TM_from_str "1RB1LC_0RC1LA_1LD0LE_1LB0LD_1RF0RG_1RE---_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RA_1RD0RE_1RB0RD_1LF0LG_1LE---_0LA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1406_17 : ~halts (TM_from_str "1RB1LC_0RC1RB_1LD0LE_1LA0RB_1LD0LF_1LG1RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LB_1RD0RE_1RA0LB_1RD0RF_1RG1LD_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1406_18 : ~halts (TM_from_str "1RB1LC_1LA---_1LD1RF_1LE0LE_1RF0LD_0RC0RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD1LF_1RE0RE_1LF0RD_0LC0LG_1LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1406_19 : ~halts (TM_from_str "1RB1LC_1LA0LE_1RD0LF_0RG0RB_1RA0RC_1LC0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RE_1LD0RF_0LG0LB_1LA0LC_1RC0RC_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1406_20 : ~halts (TM_from_str "1RB1LC_1LA0RA_0LD1RF_0LB0LE_1RE1LF_0RC0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LA_0RD1LF_0RB0RE_1LE1RF_0LC0RG_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1406_21 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_1RA1LC_1RF1LE_---0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RA_1LA1RC_1LF1RE_---0LG_1LA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1406_22 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_1RA1RG_1RF1LE_---0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RA_1LA1LG_1LF1RE_---0LG_1LA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1406_23 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD0LE_0LC0LD_1RF1LA_1LE---_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD0RE_0RC0RD_1LF1RA_1RE---_1RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1406_24 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RD1LA_0LD1RE_0RF1RF_1RB0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1LD1RA_0RD1LE_0LF1LF_1LB0RG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
