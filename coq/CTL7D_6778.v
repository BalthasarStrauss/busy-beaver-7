(* CTL7D_6778.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6778) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6778_00 : ~halts (TM_from_str "1RB0RC_1LC---_0RE0LD_0LC0LA_0RF1RG_1RA1LB_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_0LE0RD_0RC0RA_0LF1LG_1LA1RB_1LF0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6778_01 : ~halts (TM_from_str "1RB0RC_1LC---_1RG1RD_1RF0LE_1LD1LE_1RC0LA_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1LG1LD_1LF0RE_1RD1RE_1LC0RA_1LA1RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6778_02 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RE0RD_---0LE_1LF1RG_0LB0LE_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_1LE0LD_---0RE_1RF1LG_0RB0RE_0LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6778_03 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_1LE0LG_1LB0LF_0RA1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1LA0RD_1RE0RG_1RB0RF_0LA1RG_0LD---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6778_04 : ~halts (TM_from_str "1RB0RC_1RC---_1LD0LA_1RG0LE_1LA1LF_0LD0RC_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD0RA_1LG0RE_1RA1RF_0RD0LC_1LA0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6778_05 : ~halts (TM_from_str "1RB0RC_1RC---_1RD0RG_1LE0RE_1RA0LF_1LD1LD_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1LD0LG_1RE0LE_1LA0RF_1RD1RD_1RE1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6778_06 : ~halts (TM_from_str "1RB0RC_1RC---_1RD1LF_1RE0LF_1LD0RG_1RA0LC_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1LD1RF_1LE0RF_1RD0LG_1LA0RC_1LF1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6778_07 : ~halts (TM_from_str "1RB0RC_1RC0RC_0LD0RD_0RA1LE_1LG0LF_1LC0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LC_0RD0LD_0LA1RE_1RG0RF_1RC0RF_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6778_08 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LA0LD_1LE1RG_0LC0LD_1RD---_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_1RA0RD_1RE1LG_0RC0RD_1LD---_0LB1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6778_09 : ~halts (TM_from_str "1RB0RD_0RC1RG_1LD1RC_1LE1RA_0LA1RF_0LD0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LG_1RD1LC_1RE1LA_0RA1LF_0RD0RF_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6778_10 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RA0LD_0RE0LF_1LF1RE_0LB0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RB_1LA0RD_0LE0RF_1RF1LE_0RB0LG_---0LB") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6778_11 : ~halts (TM_from_str "1RB0RD_1LC0LE_0RA1LC_1RE0LE_1LF1RG_0LB0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_0LA1RC_1LE0RE_1RF1LG_0RB0RE_0LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6778_12 : ~halts (TM_from_str "1RB0RD_1LC0RB_1RG0LD_1RE0LC_1RF---_0LF1LB_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LB_1LG0RD_1LE0RC_1LF---_0RF1RB_1RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6778_13 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LF1RD_1RA0LE_0RG1LB_1LD0RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_0RF1LD_1LA0RE_0LG1RB_1RD0LB_1LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6778_14 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RE0LD_0LB0RG_0RA0RC_1LD---_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1LE0RD_0RB0LG_0LA0LC_1RD---_1LD1RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6778_15 : ~halts (TM_from_str "1RB0RD_1LC1LB_1RA0LB_1RE0RD_0RF0RC_1RG1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RB_1LA0RB_1LE0LD_0LF0LC_1LG1RA_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6778_16 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RF0LD_1LE0RG_1RB1LB_---1RA_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_1LF0RD_1RE0LG_1LB1RB_---1LA_0RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6778_17 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LE0LD_0LB0LC_0RA1RG_0RE0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_0RE0RD_0RB0RC_0LA1LG_0LE0RE_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6778_18 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RB1LD_1RE0LE_0RG0LF_1RA0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_1LB1RD_1LE0RE_0LG0RF_1LA0RD_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6778_19 : ~halts (TM_from_str "1RB0RD_1LC1RG_1LD0LC_0LE0RF_1RF---_0RA0LB_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1RD0RC_0RE0LF_1LF---_0LA0RB_1LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6778_20 : ~halts (TM_from_str "1RB0RD_1LC1RG_1LD0LC_0LE0RF_1RF---_0RA0LB_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1RD0RC_0RE0LF_1LF---_0LA0RB_1LB1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6778_21 : ~halts (TM_from_str "1RB0RD_1RC0LE_1LC1LA_0RF0LE_1RD1RA_---0RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RE_1RC1RA_0LF0RE_1LD1LA_---0LG_0LC0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6778_22 : ~halts (TM_from_str "1RB0RD_1RC1LA_1LD1RF_1RA0LE_1LF1RE_0RG0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RA_1RD1LF_1LA0RE_1RF1LE_0LG0RC_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6778_23 : ~halts (TM_from_str "1RB0RD_1RC1RB_0LA0RG_0RE1LB_0RF0LF_1LF1LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LB_0RA0LG_0LE1RB_0LF0RF_1RF1RA_---0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6778_24 : ~halts (TM_from_str "1RB0RD_1RC1RC_0LD1RC_0LE1LD_1RF0LE_0RG---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LC_0RD1LC_0RE1RD_1LF0RE_0LG---_1LA0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
