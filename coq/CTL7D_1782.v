(* CTL7D_1782.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1782) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1782_00 : ~halts (TM_from_str "1RB1RF_0LC0RD_1LE0LD_1LC0RA_1RA1LG_0LE0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LD_1RE0RD_1RC0LA_1LA1RG_0RE0LA_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1782_01 : ~halts (TM_from_str "1RB1RF_0LC0RD_1LE1LA_1LC1RA_0RD0LC_0RG0RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LD_1RE1RA_1RC1LA_0LD0RC_0LG0LD_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1782_02 : ~halts (TM_from_str "1RB1RF_0LC0RD_1RA1LD_0RE0LE_1LB1LC_1RD0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LD_1LA1RD_0LE0RE_1RB1RC_1LD0LG_0LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1782_03 : ~halts (TM_from_str "1RB1RF_0LC0RD_1RD1LA_1LE1RD_0LB1LA_---0RG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LD_1LD1RA_1RE1LD_0RB1RA_---0LG_1RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1782_04 : ~halts (TM_from_str "1RB1RF_0LC0RD_1RD1LD_1RE0LA_1LC1RC_0RG---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LD_1LD1RD_1LE0RA_1RC1LC_0LG---_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1782_05 : ~halts (TM_from_str "1RB1RF_0LC0RD_1RE1LD_0RE0LA_---1LF_1LC1RG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LD_1LE1RD_0LE0RA_---1RF_1RC1LG_1RE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1782_06 : ~halts (TM_from_str "1RB1RF_0LC0RD_1RE1LD_1LC0LC_0RA1RB_0RG0LE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LD_1LE1RD_1RC0RC_0LA1LB_0LG0RE_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1782_07 : ~halts (TM_from_str "1RB1RF_0LC0RD_1RE1LD_1LC0LC_0RA1RB_0RG1RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LD_1LE1RD_1RC0RC_0LA1LB_0LG1LC_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1782_08 : ~halts (TM_from_str "1RB1RF_0LC0RE_0LD1LC_1LA1LC_1RA---_0RG0LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LE_0RD1RC_1RA1RC_1LA---_0LG0RF_0LA1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1782_09 : ~halts (TM_from_str "1RB1RF_0LC0RE_0LD1LC_1RA1LF_0RD0RC_1LA0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LE_0RD1RC_1LA1RF_0LD0LC_1RA0RG_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1782_10 : ~halts (TM_from_str "1RB1RF_0LC0RE_0RA1LD_1RC1LB_1RD0LF_0LG---_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LE_0LA1RD_1LC1RB_1LD0RF_0RG---_1RB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1782_11 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LA1LD_0LC1LB_1RA---_0RG0LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LE_1RA1RD_0RC1RB_1LA---_0LG0RF_0LA1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1782_12 : ~halts (TM_from_str "1RB1RF_0LC0RE_1RE1LD_1LC0LA_---1RF_1LC1RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LE_1LE1RD_1RC0RA_---1LF_1RC1LG_1LF0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1782_13 : ~halts (TM_from_str "1RB1RF_0LC0RE_1RF0RD_1LE0LG_1LB0LD_0RA0LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LE_1LF0LD_1RE0RG_1RB0RD_0LA0RB_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1782_14 : ~halts (TM_from_str "1RB1RF_0LC0RF_0RD1LC_1RE0LB_1RA1RG_0RD1LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LF_0LD1RC_1LE0RB_1LA1LG_0LD1RE_---0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1782_15 : ~halts (TM_from_str "1RB1RF_0LC0RF_1LD1LC_0RE0LG_0LE1RA_0RD0RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LF_1RD1RC_0LE0RG_0RE1LA_0LD0LE_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1782_16 : ~halts (TM_from_str "1RB1RF_0LC0RG_0LE1RD_0RC0LC_0LF1LE_0RA1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LG_0RE1LD_0LC0RC_0RF1RE_0LA1RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1782_17 : ~halts (TM_from_str "1RB1RF_0LC0RG_0LE1RD_0RC0LF_0LF1LE_0RA1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LG_0RE1LD_0LC0RF_0RF1RE_0LA1RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1782_18 : ~halts (TM_from_str "1RB1RF_0LC0RG_0LE1RD_1LC0RC_0LF1LE_0RA1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LG_0RE1LD_1RC0LC_0RF1RE_0LA1RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1782_19 : ~halts (TM_from_str "1RB1RF_0LC0RG_0RD0LD_1LE1LF_1RA1RD_1RE0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LG_0LD0RD_1RE1RF_1LA1LD_1LE0RC_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1782_20 : ~halts (TM_from_str "1RB1RF_0LC0RG_1LD0LB_1LE1RE_1RA1RE_1LC0RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LG_1RD0RB_1RE1LE_1LA1LE_1RC0LD_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1782_21 : ~halts (TM_from_str "1RB1RF_0LC0RG_1LD0LC_0LE0RB_1RF1LC_1RD1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LG_1RD0RC_0RE0LB_1LF1RC_1LD1RD_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1782_22 : ~halts (TM_from_str "1RB1RF_0LC0RG_1LG1RD_1RE---_1LE0RA_1RC0LF_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LG_1RG1LD_1LE---_1RE0LA_1LC0RF_1LE1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1782_23 : ~halts (TM_from_str "1RB1RF_0LC1LB_---1LD_1LE0LD_1RF0RC_1LD1RG_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RB_---1RD_1RE0RD_1LF0LC_1RD1LG_0LA1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1782_24 : ~halts (TM_from_str "1RB1RF_0LC1LB_0RD1LA_0RE---_0RA0LF_1RD1RG_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RB_0LD1RA_0LE---_0LA0RF_1LD1LG_1RC0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
