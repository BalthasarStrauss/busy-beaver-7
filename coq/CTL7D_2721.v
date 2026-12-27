(* CTL7D_2721.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2721) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2721_00 : ~halts (TM_from_str "1RB1LD_1LC0LB_0RA0LB_1RE0RD_1RC0RF_1RD1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RB_0LA0RB_1LE0LD_1LC0LF_1LD1LG_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2721_01 : ~halts (TM_from_str "1RB1LD_1LC0LC_1RD0LB_1RG1RE_1LA0RF_1LB1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RC_1LD0RB_1LG1LE_1RA0LF_1RB1LD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2721_02 : ~halts (TM_from_str "1RB1LD_1LC0LD_0RA1LB_1LE0RF_1LF0LG_1RD0LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RD_0LA1RB_1RE0LF_1RF0RG_1LD0RC_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2721_03 : ~halts (TM_from_str "1RB1LD_1LC0RC_1LA1RA_0LE1LA_0RC0LF_1RC1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_1RA1LA_0RE1RA_0LC0RF_1LC1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2721_04 : ~halts (TM_from_str "1RB1LD_1LC0RC_1RB1RA_0LE1LA_1RF0LF_1RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_1LB1LA_0RE1RA_1LF0RF_1LB1RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2721_05 : ~halts (TM_from_str "1RB1LD_1LC0RD_1RD0RA_0LE1LD_1RF0LF_0RB1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LD_1LD0LA_0RE1RD_1LF0RF_0LB1RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2721_06 : ~halts (TM_from_str "1RB1LD_1LC0RD_1RD1RC_0LE1LD_1RF0LF_0RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LD_1LD1LC_0RE1RD_1LF0RF_0LB1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2721_07 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD0LB_1RB1LF_1LB0RA_1LG---_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RD0RB_1LB1RF_1RB0LA_1RG---_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2721_08 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LD0LB_1RE1LF_1LB0RA_0LD0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RD0RB_1LE1RF_1RB0LA_0RD0RG_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2721_09 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LE1RA_---0RE_0LF1LE_1RG0LG_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RE1LA_---0LE_0RF1RE_1LG0RG_0LB1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2721_10 : ~halts (TM_from_str "1RB1LD_1LC0RF_0RD0LB_1LA1LE_1RF0LF_1LG0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_0LD0RB_1RA1RE_1LF0RF_1RG0LC_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2721_11 : ~halts (TM_from_str "1RB1LD_1LC1LE_---1RD_1LA0LA_0LA1RF_0RC1RG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RE_---1LD_1RA0RA_0RA1LF_0LC1LG_0LE1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2721_12 : ~halts (TM_from_str "1RB1LD_1LC1RE_0RA1LC_1LA0LF_0RA1RE_0LC0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_0LA1RC_1RA0RF_0LA1LE_0RC0RG_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2721_13 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LE0RA_0LC0LF_1LF0LG_1RB1LA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1RE0LA_0RC0RF_1RF0RG_1LB1RA_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2721_14 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LD0RC_0LE0RE_1RF0LF_0RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1RD0LC_0RE0LE_1LF0RF_0LB1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2721_15 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RE_1LE0LA_1RF1RA_---1LG_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA0LE_1RE0RA_1LF1LA_---1RG_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2721_16 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LA1RD_1RF1RE_---0LA_1RB1LG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RA1LD_1LF1LE_---0RA_1LB1RG_0RC0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2721_17 : ~halts (TM_from_str "1RB1LD_1RC1LA_1LB0RF_0RE0LB_1RG0LA_0RA1RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RA_1RB0LF_0LE0RB_1LG0RA_0LA1LD_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2721_18 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA0RE_1RG0LA_1RF0LE_1RA0RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_1RA0LE_1LG0RA_1LF0RE_1LA0LD_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2721_19 : ~halts (TM_from_str "1RB1LD_1RC1LF_0LA1RE_1RB1LB_1LA0RC_0LG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RF_0RA1LE_1LB1RB_1RA0LC_0RG0RC_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2721_20 : ~halts (TM_from_str "1RB1LD_1RC1RA_0LA0RG_1RF0LE_0RD0LD_1LF0LB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_0RA0LG_1LF0RE_0LD0RD_1RF0RB_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2721_21 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RA_---1LE_1LC0LF_1LG0RA_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA1LA_---1RE_1RC0RF_1RG0LA_0LD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2721_22 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RA_1LE0RA_1LF0LD_0LG0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA1LA_1RE0LA_1RF0RD_0RG0LA_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2721_23 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RA_1LE0RA_1LF0LD_0LG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA1LA_1RE0LA_1RF0RD_0RG1LA_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2721_24 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0RE_0LA0LB_0LA1RF_1RG1RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA0LE_0RA0RB_0RA1LF_1LG1LC_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
