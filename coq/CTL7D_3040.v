(* CTL7D_3040.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3040) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3040_00 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD0LA_1LE0RC_0RA0LF_1RE1LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1LD0RA_1RE0LC_0LA0RF_1LE1RC_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3040_01 : ~halts (TM_from_str "1RB0LG_0LC---_1RE1RD_0RC1LG_1LF0RG_1RB1LG_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC---_1LE1LD_0LC1RG_1RF0LG_1LB1RG_0RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3040_02 : ~halts (TM_from_str "1RB0LG_0LC0RA_0LE1LD_1RC1RD_---1LF_---1LA_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_0RE1RD_1LC1LD_---1RF_---1RA_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3040_03 : ~halts (TM_from_str "1RB0LG_0LC0RD_0LA1LA_0RE---_0RF0LA_0LG0RG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_0RA1RA_0LE---_0LF0RA_0RG0LG_1RC0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3040_04 : ~halts (TM_from_str "1RB0LG_0LC1LD_0RE1LD_0LE1LD_1RF0LF_1RA1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RD_0LE1RD_0RE1RD_1LF0RF_1LA1RG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3040_05 : ~halts (TM_from_str "1RB0LG_0LC1LE_1LA0LD_1LC0RF_1RD1LE_0RE0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RE_1RA0RD_1RC0LF_1LD1RE_0LE0LE_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3040_06 : ~halts (TM_from_str "1RB0LG_0RC---_1LD1LF_1RE1LA_1LC0LF_0LG0RG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC---_1RD1RF_1LE1RA_1RC0RF_0RG0LG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3040_07 : ~halts (TM_from_str "1RB0LG_0RC0RB_0LD0RA_1LE1LF_1RC1LF_1LD---_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LB_0RD0LA_1RE1RF_1LC1RF_1RD---_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3040_08 : ~halts (TM_from_str "1RB0LG_0RC1LC_1LD0RA_1LE0LA_0RD1LF_0LG---_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1RC_1RD0LA_1RE0RA_0LD1RF_0RG---_1LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3040_09 : ~halts (TM_from_str "1RB0LG_0RC1RA_1RD0LG_0RE1RA_1RF---_1RG1RF_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1LD0RG_0LE1LA_1LF---_1LG1LF_1RA0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3040_10 : ~halts (TM_from_str "1RB0LG_0RC1RC_0RD0RF_1LE0RG_1LF---_1LA1LA_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LC_0LD0LF_1RE0LG_1RF---_1RA1RA_1LE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3040_11 : ~halts (TM_from_str "1RB0LG_1LC---_1RA0RD_1RG1RE_1RF0RF_1LG1LC_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1LA0LD_1LG1LE_1LF0LF_1RG1RC_0LC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3040_12 : ~halts (TM_from_str "1RB0LG_1LC0LD_1RE1LA_1RC1LB_0LE0RF_1RB0RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_1LE1RA_1LC1RB_0RE0LF_1LB0LC_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3040_13 : ~halts (TM_from_str "1RB0LG_1LC0LF_1RD0LB_1RE0RC_0RA---_0LG1LB_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RF_1LD0RB_1LE0LC_0LA---_0RG1RB_0LE0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3040_14 : ~halts (TM_from_str "1RB0LG_1LC0RA_0LE1RD_1LF0RB_1LA0LF_1LE1LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_0RE1LD_1RF0LB_1RA0RF_1RE1RD_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3040_15 : ~halts (TM_from_str "1RB0LG_1LC0RB_1LF1RD_1RE1RD_1RC0RA_---1LG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LB_1RF1LD_1LE1LD_1LC0LA_---1RG_0RA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3040_16 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE1LD_1LB1LC_1LA---_0RB1LA_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE1RD_1RB1RC_1RA---_0LB1RA_1RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3040_17 : ~halts (TM_from_str "1RB0LG_1LC1RA_---0RD_0RF1LE_0LD1LE_0RB1RD_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_---0LD_0LF1RE_0RD1RE_0LB1LD_1RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3040_18 : ~halts (TM_from_str "1RB0LG_1RC---_1RD0LF_1LE0RE_1RA1LC_0LA0LC_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD0RF_1RE0LE_1LA1RC_0RA0RC_1LD1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3040_19 : ~halts (TM_from_str "1RB0LG_1RC0RA_1RD0RC_0LE1LD_0LF1LC_1RG---_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1LD0LC_0RE1RD_0RF1RC_1LG---_1RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3040_20 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD0LC_0LE0LC_0RA1RF_0RD1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD0RC_0RE0RC_0LA1LF_0LD1LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3040_21 : ~halts (TM_from_str "1RB0LG_1RC1LF_1LD0RE_1LA1LC_1RA0RF_0RB0LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RF_1RD0LE_1RA1RC_1LA0LF_0LB0RF_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3040_22 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_0LA1LE_---1LF_1LD1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_0RA1RE_---1RF_1RD1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3040_23 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RA_---1LE_0RA0LF_0LE0LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LA_---1RE_0LA0RF_0RE0RC_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3040_24 : ~halts (TM_from_str "1RB0LG_1RC1RG_0LD1LE_---0RE_1LF0RB_0LA0RC_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LG_0RD1RE_---0LE_1RF0LB_0RA0LC_1LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
