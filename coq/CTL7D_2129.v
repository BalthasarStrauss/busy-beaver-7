(* CTL7D_2129.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2129) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2129_00 : ~halts (TM_from_str "1RB1LC_1RC1RD_1LA0LB_0LA1RE_1RC0RF_---1RG_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LD_1RA0RB_0RA1LE_1LC0LF_---1LG_0LD1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2129_01 : ~halts (TM_from_str "1RB1LC_1RC1RD_1LD0RG_0LA1LE_1LD0LF_1RA0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LD_1RD0LG_0RA1RE_1RD0RF_1LA0RB_---1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2129_02 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LA0LD_0RE1LA_0LC---_0RG1RB_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RA0RD_0LE1RA_0RC---_0LG1LB_1LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2129_03 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LD0LG_1RE1LA_0LG0RB_0RC0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RD0RG_1LE1RA_0RG0LB_0LC0LD_---0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2129_04 : ~halts (TM_from_str "1RB1LD_0LC---_0LF1RD_1RE0LA_1LA0RF_1RG0RB_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_0RF1LD_1LE0RA_1RA0LF_1LG0LB_0RD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2129_05 : ~halts (TM_from_str "1RB1LD_0LC0LA_1LD0LD_1RE0LC_1RF0RG_1LA---_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0RA_1RD0RD_1LE0RC_1LF0LG_1RA---_1LE1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2129_06 : ~halts (TM_from_str "1RB1LD_0LC0RF_---1LD_0LE1LG_1LA0LE_1LA1RF_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_---1RD_0RE1RG_1RA0RE_1RA1LF_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2129_07 : ~halts (TM_from_str "1RB1LD_0LC1LA_---1LA_1LE0LB_0LF0LE_1RF0RG_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RA_---1RA_1RE0RB_0RF0RE_1LF0LG_1RB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2129_08 : ~halts (TM_from_str "1RB1LD_1LC---_1LF1RA_1RE0LD_1RC1RF_0RG1RE_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_1RF1LA_1LE0RD_1LC1LF_0LG1LE_1RB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2129_09 : ~halts (TM_from_str "1RB1LD_1LC0LF_0RD1LB_1RG1RE_---1RA_1LB0RD_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RF_0LD1RB_1LG1LE_---1LA_1RB0LD_1LF1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2129_10 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LF1LD_1RD1LE_1LB0LE_1RA1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LB_0RF1RD_1LD1RE_1RB0RE_1LA1RG_---0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2129_11 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_1LE0LA_0LC1LG_0RB1RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_1RE0RA_0RC1RG_0LB1LB_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2129_12 : ~halts (TM_from_str "1RB1LD_1LC1LE_---1RD_1LA0LA_0RF1RE_0LA1RG_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RE_---1LD_1RA0RA_0LF1LE_0RA1LG_0LC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2129_13 : ~halts (TM_from_str "1RB1LD_1LC1LE_1LA1RC_1LA0LA_0RD1RF_0RG0RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RE_1RA1LC_1RA0RA_0LD1LF_0LG0LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2129_14 : ~halts (TM_from_str "1RB1LD_1LC1RD_1RD1LC_0RF1LE_---0LC_0RA1RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_1LD1RC_0LF1RE_---0RC_0LA1LG_0LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2129_15 : ~halts (TM_from_str "1RB1LD_1LC1RE_---1LD_1LE0LA_0RF1LG_0LA1RB_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---1RD_1RE0RA_0LF1RG_0RA1LB_0RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2129_16 : ~halts (TM_from_str "1RB1LD_1LC1RE_---1RD_1LA0LA_0RF1RE_0LA1RG_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_---1LD_1RA0RA_0LF1LE_0RA1LG_0LC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2129_17 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LE0RD_0RG1LC_1RA1LE_1LD0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_0RE0LD_0LG1RC_1LA1RE_1RD0LA_---0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2129_18 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LD0RD_0LE1LD_1RF0LF_0RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1RD0LD_0RE1RD_1LF0RF_0LB1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2129_19 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RG1RA_---0LE_1RF0LF_0RB1LD_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1LG1LA_---0RE_1LF0RF_0LB1RD_1LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2129_20 : ~halts (TM_from_str "1RB1LD_1LC1RG_---0RA_1RE1LE_0LF0LD_1RG1LA_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_---0LA_1LE1RE_0RF0RD_1LG1RA_1LC1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2129_21 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA0RA_0LD0LE_1LB---_1RG0RF_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RA0LA_0RD0RE_1RB---_1LG0LF_1RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2129_22 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA0RG_0RE0LE_1LF0LC_0LB0LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA0LG_0LE0RE_1RF0RC_0RB0RD_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2129_23 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1LF_0LA0LE_1RA0LC_0LG0RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1RF_0RA0RE_1LA0RC_0RG0LD_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2129_24 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RB_1RF0LE_0LF0LC_0RB1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LB_1LF0RE_0RF0RC_0LB1RG_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
