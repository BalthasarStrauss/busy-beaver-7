(* CTL7D_5181.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5181) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5181_00 : ~halts (TM_from_str "1RB0LC_1RC0RE_1RD1LF_0LE0RG_---1LC_0LC1RE_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1LD1RF_0RE0LG_---1RC_0RC1LE_0LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5181_01 : ~halts (TM_from_str "1RB0LC_1RC1LE_1LD0RE_1LA0LD_1RC0RF_---1RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RE_1RD0LE_1RA0RD_1LC0LF_---1LG_0LD1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5181_02 : ~halts (TM_from_str "1RB0LC_1RC1RA_0LD0RD_0LF1RE_1RF---_1LA0RG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LA_0RD0LD_0RF1LE_1LF---_1RA0LG_0LA0LE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5181_03 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD1LE_1RF1RE_0LC1LE_---0RG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD1RE_1LF1LE_0RC1RE_---0LG_0LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5181_04 : ~halts (TM_from_str "1RB0LD_0LC0RF_1LA0LD_0LE---_0LF1LC_1RG0RC_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LF_1RA0RD_0RE---_0RF1RC_1LG0LC_0LA0RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5181_05 : ~halts (TM_from_str "1RB0LD_0RC0LE_1RD1RB_1LB0RA_1LF0RG_0LB1LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RE_1LD1LB_1RB0LA_1RF0LG_0RB1RF_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5181_06 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RF_1LE0LG_0LA0RA_0RA0RC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LF_1RE0RG_0RA0LA_0LA0LC_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5181_07 : ~halts (TM_from_str "1RB0LD_0RC1LE_1RD0RA_1LA0LF_1RD0LB_1RG1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RE_1LD0LA_1RA0RF_1LD0RB_1LG1RG_0RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5181_08 : ~halts (TM_from_str "1RB0LD_0RC1RB_1RD1LC_1LE0RA_0LF1LD_0RA0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LB_1LD1RC_1RE0LA_0RF1RD_0LA0RG_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5181_09 : ~halts (TM_from_str "1RB0LD_1LC0LB_1LD0RB_0RE0LB_1RC1RF_1LA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RB_1RD0LB_0LE0RB_1LC1LF_1RA1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5181_10 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LD0LD_0RE1LA_1LB1RF_0RG1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LD_1RD0RD_0LE1RA_1RB1LF_0LG1LE_---0RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5181_11 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LD0LD_0RE1LA_1LB1RF_1RG1RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LD_1RD0RD_0LE1RA_1RB1LF_1LG1LE_---1RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5181_12 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LD1LB_0RE1LA_1LB1RF_1RG1RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LD_1RD1RB_0LE1RA_1RB1LF_1LG1LE_---1RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5181_13 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LF1RB_1LE0RB_1LC0LG_0RE0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LD_1RF1LB_1RE0LB_1RC0RG_0LE0RC_1RA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5181_14 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LF1LD_0RE0RF_1RA0LC_1RD0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1RF1RD_0LE0LF_1LA0RC_1LD0RG_1RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5181_15 : ~halts (TM_from_str "1RB0LD_1LC1RF_---1LD_0LE0RF_1LA1LC_1RA0LG_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_---1RD_0RE0LF_1RA1RC_1LA0RG_0RA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5181_16 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RA_0LC0LE_0LB1LF_---0LG_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LA_0RC0RE_0RB1RF_---0RG_0LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5181_17 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RF_1RF1LE_0LF1LA_1RA0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA1LF_1LF1RE_0RF1RA_1LA0LG_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5181_18 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RG_1RB1RE_0LA1LF_0LD0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LG_1LB1LE_0RA1RF_0RD0RE_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5181_19 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1RG_0LE0RA_1LA0RF_1LD1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD1LG_0RE0LA_1RA0LF_1RD1LA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5181_20 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA1LB_1RE0LC_1RF---_0LG0RF_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LD_1RA1RB_1LE0RC_1LF---_0RG0LF_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5181_21 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RA_1RG1LE_0LF0LD_1RB0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LA_1LG1RE_0RF0RD_1LB0RF_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5181_22 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0LD_1LE1RE_1LA1LA_---1RG_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD0RD_1RE1LE_1RA1RA_---1LG_0LC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5181_23 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1LE_1RB1LC_1RA1RD_---0RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1RE_1LB1RC_1LA1LD_---0LG_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5181_24 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD1LE_1RB1LC_1RA1RD_---0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD1RE_1LB1RC_1LA1LD_---0LG_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
