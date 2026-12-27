(* CTL7D_5173.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5173) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5173_00 : ~halts (TM_from_str "1RB1LG_0RC1RC_1RD1RE_1LE0RC_---0LF_1LC1LA_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LC_1LD1LE_1RE0LC_---0RF_1RC1RA_0RA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5173_01 : ~halts (TM_from_str "1RB1LG_0RC1RD_1RD1LG_1RE1RB_1LF---_0LC0LA_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LD_1LD1RG_1LE1LB_1RF---_0RC0RA_1RA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5173_02 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RF0LD_1LE0RA_1RB0LA_0LA0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LF0RD_1RE0LA_1LB0RA_0RA0LE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5173_03 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RB0LD_1RA0RF_0LA0RC_1LE---_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0LB0RD_1LA0LF_0RA0LC_1RE---_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5173_04 : ~halts (TM_from_str "1RB1LG_1LC1RD_1RA0LD_1LE0RC_0LF0LA_0RB1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_1LA0RD_1RE0LC_0RF0RA_0LB1RD_---0LB") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5173_05 : ~halts (TM_from_str "1RB1LG_1RC0LG_1LD0RD_1RE0LD_1RF---_0LA0RF_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RG_1RD0LD_1LE0RD_1LF---_0RA0LF_0RB1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5173_06 : ~halts (TM_from_str "1RB1RA_0LC0RF_1LA1LD_1LE0LE_1RF0LC_1LC0RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LF_1RA1RD_1RE0RE_1LF0RC_1RC0LG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5173_07 : ~halts (TM_from_str "1RB1RA_0LC0RG_0LE1LD_1LC0LC_1RF0RE_1LA---_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LG_0RE1RD_1RC0RC_1LF0LE_1RA---_0RC0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5173_08 : ~halts (TM_from_str "1RB1RA_0RC0LE_1LD0RG_1LE1LC_0RA0LF_0LD0LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RE_1RD0LG_1RE1RC_0LA0RF_0RD0RB_---1RD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5173_09 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RE0LA_---1RF_0RG0RA_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LE0RA_---1LF_0LG0LA_1LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5173_10 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RE0LA_---1RF_1RG0RA_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LE0RA_---1LF_1LG0LA_0LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5173_11 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RE0LA_---1RF_1RG0RA_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LE0RA_---1LF_1LG0LA_0LB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5173_12 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RE0LA_1RG1RF_0RD0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LE0RA_1LG1LF_0LD0LA_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5173_13 : ~halts (TM_from_str "1RB1RA_1LC0LE_1LD0LB_0RA0LF_0RA0RF_1RG---_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_1RD0RB_0LA0RF_0LA0LF_1LG---_0LC0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5173_14 : ~halts (TM_from_str "1RB1RA_1RC0LF_0LD0RG_1LA1RE_1LF0RB_---0LG_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RF_0RD0LG_1RA1LE_1RF0LB_---0RG_1LD1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5173_15 : ~halts (TM_from_str "1RB1RA_1RC0RF_0LD0LE_1LF1LC_0LD1LE_1LG0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_0RD0RE_1RF1RC_0RD1RE_1RG0LA_0LA---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5173_16 : ~halts (TM_from_str "1RB1RA_1RC0RF_0LD0RG_0LE1LD_0LF1RC_1RA1RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_0RD0LG_0RE1RD_0RF1LC_1LA1LB_---1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5173_17 : ~halts (TM_from_str "1RB1RB_0RC0RG_1LD1LA_0LD1LE_1LF0LE_1RA---_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LG_1RD1RA_0RD1RE_1RF0RE_1LA---_0LG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5173_18 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LE0LD_0LC1LD_1RF1RE_1RA1LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LG_0RE0RD_0RC1RD_1LF1LE_1LA1RB_---1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5173_19 : ~halts (TM_from_str "1RB1RB_1LC1RE_0LC0LD_1LA1LF_0RE0RB_1LG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LE_0RC0RD_1RA1RF_0LE0LB_1RG0RF_1LA---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5173_20 : ~halts (TM_from_str "1RB1RC_0LA1RE_1RD1LG_1LB0RA_1LC0LF_1LA1LE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LE_1LD1RG_1RB0LA_1RC0RF_1RA1RE_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5173_21 : ~halts (TM_from_str "1RB1RC_0LA1RF_1RD1LG_0LE0RA_1LA1LF_1LC0LE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LF_1LD1RG_0RE0LA_1RA1RF_1RC0RE_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5173_22 : ~halts (TM_from_str "1RB1RC_0RC1LF_1LD0RA_1LA0LE_0LB---_1RB0LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RF_1RD0LA_1RA0RE_0RB---_1LB0RG_0RA0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5173_23 : ~halts (TM_from_str "1RB1RC_1LC1LD_0RF0RB_1LE1LB_0RD0LB_---1RG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RD_0LF0LB_1RE1RB_0LD0RB_---1LG_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5173_24 : ~halts (TM_from_str "1RB1RD_0RC1RB_1RD0RG_1LA1LE_1LF1LE_1LD0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LB_1LD0LG_1RA1RE_1RF1RE_1RD0RD_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
