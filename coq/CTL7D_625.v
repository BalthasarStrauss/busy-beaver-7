(* CTL7D_625.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 625) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_625_00 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LD0LE_0RA1LE_1RA1LF_0LB1RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RG_1RD0RE_0LA1RE_1LA1RF_0RB1LC_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_625_01 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LD1RA_1RE0LD_1RF---_1LB0RB_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RG_1RD1LA_1LE0RD_1LF---_1RB0LB_0LA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_625_02 : ~halts (TM_from_str "1RB0RD_1RC0LG_1LD1RF_1RA0LE_1LD0LD_0RG---_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RG_1RD1LF_1LA0RE_1RD0RD_0LG---_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_625_03 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA0LE_1LE1RA_1LC1LF_1LG0RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_0RA0RE_1RE1LA_1RC1RF_1RG0LD_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_625_04 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA1RG_1LE0LF_0LF0LD_1LB0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_0RA1LG_1RE0RF_0RF0RD_1RB0RE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_625_05 : ~halts (TM_from_str "1RB0RD_1RC0RA_0RD0RF_1LE0LD_0LF1LD_1LA1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_0LD0LF_1RE0RD_0RF1RD_1RA1LG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_625_06 : ~halts (TM_from_str "1RB0RD_1RC0RA_0RD1RE_1LE0LC_0LF1LG_1LA0LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_0LD1LE_1RE0RC_0RF1RG_1RA0RD_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_625_07 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LA0LB_1RE1LE_1LF0RB_0LC0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_1RA0RB_1LE1RE_1RF0LB_0RC0RG_0RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_625_08 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LA0LD_1RF1RE_1LC0RF_1LG1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_1RA0RD_1LF1LE_1RC0LF_1RG1LF_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_625_09 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LA0RB_0LG1LE_0LF---_1LG0LG_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_1RA0LB_0RG1RE_0RF---_1RG0RG_1LC1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_625_10 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LA0RD_1RA0LE_1LD0LF_1LE0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_1RA0LD_1LA0RE_1RD0RF_1RE0LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_625_11 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LA0RF_1RA0LE_1LD0LF_1LE0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_1RA0LF_1LA0RE_1RD0RF_1RE0LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_625_12 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LA1RC_---0LE_0LF1LF_1RG1LE_0RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_1RA1LC_---0RE_0RF1RF_1LG1RE_0LE0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_625_13 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LA1RC_---0LE_0LF1LF_1RG1LE_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_1RA1LC_---0RE_0RF1RF_1LG1RE_1LG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_625_14 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LD0LD_1LA0LE_0RC0LF_0LB1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_1RD0RD_1RA0RE_0LC0RF_0RB1RG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_625_15 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LD0RE_0LC0LE_0RA0LF_1LG---_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_1RD0LE_0RC0RE_0LA0RF_1RG---_0RA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_625_16 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LD0RG_1LF0LE_1LB0LF_0LE0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_1RD0LG_1RF0RE_1RB0RF_0RE0RD_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_625_17 : ~halts (TM_from_str "1RB0RD_1RC0RA_1RD---_0LE1LD_1RF0LF_1RG1LA_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_1LD---_0RE1RD_1LF0RF_1LG1RA_1RD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_625_18 : ~halts (TM_from_str "1RB0RD_1RC0RB_1RD0RF_1LE1RG_0RB0LF_1RA0LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LB_1LD0LF_1RE1LG_0LB0RF_1LA0RD_1RF---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_625_19 : ~halts (TM_from_str "1RB0RD_1RC0RC_0LA1LE_1RE---_1LF1RA_0RE0LG_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LC_0RA1RE_1LE---_1RF1LA_0LE0RG_0RF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_625_20 : ~halts (TM_from_str "1RB0RD_1RC0RC_1LD0RF_1RA0LE_1LD0LE_1LA0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LC_1RD0LF_1LA0RE_1RD0RE_1RA0LG_0RA---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_625_21 : ~halts (TM_from_str "1RB0RD_1RC0RC_1LD1RG_1RA0LE_1LD0LF_1RF1LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LC_1RD1LG_1LA0RE_1RD0RF_1LF1RE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_625_22 : ~halts (TM_from_str "1RB0RD_1RC0RD_0LA---_0LE1RG_1LF1LD_1RG0LF_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LD_0RA---_0RE1LG_1RF1RD_1LG0RF_1RE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_625_23 : ~halts (TM_from_str "1RB0RD_1RC0RD_0LB---_0LE1RG_1LF1LD_1RG0LF_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LD_0RB---_0RE1LG_1RF1RD_1LG0RF_1RE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_625_24 : ~halts (TM_from_str "1RB0RD_1RC0RD_1LD0RE_1LE1LC_1RF0LD_---0RG_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LD_1RD0LE_1RE1RC_1LF0RD_---0LG_0RC0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
