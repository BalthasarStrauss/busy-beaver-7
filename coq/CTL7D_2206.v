(* CTL7D_2206.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2206) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2206_00 : ~halts (TM_from_str "1RB1RG_1RC1LD_1RD0LF_1RE0RC_1LF0RA_1LC0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RD_1LD0RF_1LE0LC_1RF0LA_1RC0RC_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2206_01 : ~halts (TM_from_str "1RB1RG_1RC1LD_1RD1RC_0LE1LB_---1RF_1LG0LF_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RD_1LD1LC_0RE1RB_---1LF_1RG0RF_0LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2206_02 : ~halts (TM_from_str "1RB1RG_1RC1LD_1RD1RC_1LE1LB_---0LF_1LG0LF_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RD_1LD1LC_1RE1RB_---0RF_1RG0RF_0LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2206_03 : ~halts (TM_from_str "1RB1RG_1RC1LE_0RD1RA_0LE1RF_1LB0LE_---0RG_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_0LD1LA_0RE1LF_1RB0RE_---0LG_1LE0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2206_04 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD---_1RA0LE_1LD1LF_0RB0LB_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_1RD---_1LA0RE_1RD1RF_0LB0RB_1LD0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2206_05 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD0RA_1RD0LC_0RD0LF_0LG---_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_1RD0LA_1LD0RC_0LD0RF_0RG---_1RB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2206_06 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD1LE_0LE0LD_0RF0LA_1LG---_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_1RD1RE_0RE0RD_0LF0RA_1RG---_0LA0LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2206_07 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD1LE_0LE0LD_0RF0LA_1RG---_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_1RD1RE_0RE0RD_0LF0RA_1LG---_0LA0LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2206_08 : ~halts (TM_from_str "1RB1RG_1RC1LE_1RD0LE_1LC1RA_0LF0LB_0RD0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_1LD0RE_1RC1LA_0RF0RB_0LD0RE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2206_09 : ~halts (TM_from_str "1RB1RG_1RC1LE_1RD0RD_1LB1RA_1LF0LB_1RD0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_1LD0LD_1RB1LA_1RF0RB_1LD0RE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2206_10 : ~halts (TM_from_str "1RB1RG_1RC1LE_1RD0RD_1LD0LE_1RF0LB_---0RG_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_1LD0LD_1RD0RE_1LF0RB_---0LG_1LA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2206_11 : ~halts (TM_from_str "1RB1RG_1RC1LE_1RD1RE_1LB0RA_1LB0LF_1LE0RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RE_1LD1LE_1RB0LA_1RB0RF_1RE0LB_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2206_12 : ~halts (TM_from_str "1RB1RG_1RC1LF_0RD0LD_1LE1RA_0LF1LF_0RC0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RF_0LD0RD_1RE1LA_0RF1RF_0LC0RE_0LF---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2206_13 : ~halts (TM_from_str "1RB1RG_1RC1LF_1LD1LA_---0LE_1RB0LF_1LB1LG_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RF_1RD1RA_---0RE_1LB0RF_1RB1RG_0RD0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2206_14 : ~halts (TM_from_str "1RB1RG_1RC1LF_1RD1LA_0LE1LA_0LA0LB_---1LD_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RF_1LD1RA_0RE1RA_0RA0RB_---1RD_1RC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2206_15 : ~halts (TM_from_str "1RB1RG_1RC1LF_1RD1RA_0LE1LA_0LA0LB_---1LD_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RF_1LD1LA_0RE1RA_0RA0RB_---1RD_1RD0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2206_16 : ~halts (TM_from_str "1RB1RG_1RC1LF_1RD1RF_0LE1LA_0LA0LB_---1LD_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RF_1LD1LF_0RE1RA_0RA0RB_---1RD_1RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2206_17 : ~halts (TM_from_str "1RB1RG_1RC1LG_1LD1LC_1RG1LE_0LC1LF_0LB---_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RG_1RD1RC_1LG1RE_0RC1RF_0RB---_1LC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2206_18 : ~halts (TM_from_str "1RB1RG_1RC1LG_1RD0RE_0LE---_0RG1LF_1RA1LE_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RG_1LD0LE_0RE---_0LG1RF_1LA1RE_0RF0RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2206_19 : ~halts (TM_from_str "1RB1RG_1RC1LG_1RD1LC_1LE1RF_1LB1LD_---0RA_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RG_1LD1RC_1RE1LF_1RB1RD_---0LA_0RE0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2206_20 : ~halts (TM_from_str "1RB1RG_1RC1RA_0LD0LE_0RG0RE_1LF0RA_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_0RD0RE_0LG0LE_1RF0LA_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2206_21 : ~halts (TM_from_str "1RB1RG_1RC1RA_0RD0RC_0LE1LE_1LF0LD_1RB0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_0LD0LC_0RE1RE_1RF0RD_1LB0RE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2206_22 : ~halts (TM_from_str "1RB1RG_1RC1RA_0RD0RE_0LE1LE_1LF0LD_1RB0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_0LD0LE_0RE1RE_1RF0RD_1LB0RE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2206_23 : ~halts (TM_from_str "1RB1RG_1RC1RA_0RD1RB_1RE0LG_0RF0LB_1LG---_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_0LD1LB_1LE0RG_0LF0RB_1RG---_1RD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2206_24 : ~halts (TM_from_str "1RB1RG_1RC1RA_1LD---_1RE1LD_1LG0RF_1LA0LG_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LA_1RD---_1LE1RD_1RG0LF_1RA0RG_0LD0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
