(* CTL7D_5766.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5766) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5766_00 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LC1RA_1LE0RE_1LD0RF_0RG0RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0RC1LA_1RE0LE_1RD0LF_0LG0LB_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5766_01 : ~halts (TM_from_str "1RB1RD_1LC1LF_0RE1LD_0LB0LG_0LB0RA_---0RG_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0LE1RD_0RB0RG_0RB0LA_---0LG_0RC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5766_02 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LD---_0RE0RE_1LF0RD_0LF1LA_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LG_1RD---_0LE0LE_1RF0LD_0RF1RA_0LF0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5766_03 : ~halts (TM_from_str "1RB1RE_0LC0LC_0RF0LD_1LE0RG_1LC0RA_0RD1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RC_0LF0RD_1RE0LG_1RC0LA_0LD1LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5766_04 : ~halts (TM_from_str "1RB1RE_0LC0LG_1LD1LC_0RE0LB_1RF0RA_1LC0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RG_1RD1RC_0LE0RB_1LF0LA_1RC0LE_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5766_05 : ~halts (TM_from_str "1RB1RE_0RC0RG_1RD0RA_1LE0LD_1RC1LF_1LA1RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_1LD0LA_1RE0RD_1LC1RF_1RA1LD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5766_06 : ~halts (TM_from_str "1RB1RE_0RC1LB_1RD0LB_0RE1RC_1LE0LF_1LG1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RB_1LD0RB_0LE1LC_1RE0RF_1RG1LF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5766_07 : ~halts (TM_from_str "1RB1RE_0RC1LD_1RD0RA_1LB0RG_1RD1RF_---1RC_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RD_1LD0LA_1RB0LG_1LD1LF_---1LC_0RB1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5766_08 : ~halts (TM_from_str "1RB1RE_1LC---_1LG1LD_0RE1LC_0RF0LD_1RA1RE_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RG1RD_0LE1RC_0LF0RD_1LA1LE_1LA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5766_09 : ~halts (TM_from_str "1RB1RE_1LC0LG_0LA1LD_1LE1LF_1RA0RA_1LG0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RG_0RA1RD_1RE1RF_1LA0LA_1RG0RC_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5766_10 : ~halts (TM_from_str "1RB1RE_1LC0RB_1LD1LA_0LC1LE_1LF0LF_1RG0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_1RD1RA_0RC1RE_1RF0RF_1LG0LA_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5766_11 : ~halts (TM_from_str "1RB1RE_1LC1LB_---1LD_0RE0LE_1RA0RF_0LG1LF_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_---1RD_0LE0RE_1LA0LF_0RG1RF_0LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5766_12 : ~halts (TM_from_str "1RB1RE_1LC1RE_0LF0LD_1LA---_0RB1LG_0LC0LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LE_0RF0RD_1RA---_0LB1RG_0RC0RG_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5766_13 : ~halts (TM_from_str "1RB1RE_1RC0LG_1LD1RF_0RD1LE_1RF0LB_1RA1RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RG_1RD1LF_0LD1RE_1LF0RB_1LA1LC_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5766_14 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD0LC_0RE1LF_1LC1LB_0RB1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LG_1LD0RC_0LE1RF_1RC1RB_0LB1RD_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5766_15 : ~halts (TM_from_str "1RB1RF_0LB1RC_0RD0RC_1RE0LG_1LA---_1LB0RF_1LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RB1LC_0LD0LC_1LE0RG_1RA---_1RB0LF_1RG1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5766_16 : ~halts (TM_from_str "1RB1RF_0LC0RF_---1LD_1LE0LD_0RB1LG_1RD1RA_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LF_---1RD_1RE0RD_0LB1RG_1LD1LA_0LA1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5766_17 : ~halts (TM_from_str "1RB1RF_0RC0RB_0RD0LD_1LE0RF_0LE1RA_1LG---_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LB_0LD0RD_1RE0LF_0RE1LA_1RG---_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5766_18 : ~halts (TM_from_str "1RB1RF_0RC1LC_1LD0LG_1LE0LE_0RF0LB_0RA0RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RC_1RD0RG_1RE0RE_0LF0RB_0LA0LC_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5766_19 : ~halts (TM_from_str "1RB1RF_1LC0LD_1LF1LA_---0LE_1LB1LC_1RG0RF_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RD_1RF1RA_---0RE_1RB1RC_1LG0LF_1RD1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5766_20 : ~halts (TM_from_str "1RB1RF_1LC0LE_0RD1LB_0RA1RD_0RC1LB_1RG0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_0LD1RB_0LA1LD_0LC1RB_1LG0LA_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5766_21 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RB0LD_0LE0LC_1RA0LG_0RE---_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LB0RD_0RE0RC_1LA0RG_0LE---_1LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5766_22 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RD0LD_1LE0RG_0RA1LB_0RD---_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_1LD0RD_1RE0LG_0LA1RB_0LD---_1LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5766_23 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LE0LD_1LE1LF_1RB1LG_0RB0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_0RE0RD_1RE1RF_1LB1RG_0LB0RC_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5766_24 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LE_0RB1LC_0LC1RG_0LD1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1RE_0LB1RC_0RC1LG_0RD1LB_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
