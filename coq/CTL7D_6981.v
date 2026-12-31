(* CTL7D_6981.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6981) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6981_00 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RD1LB_0RF0LE_1RF0LC_0RA0RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LD1RB_0LF0RE_1LF0RC_0LA0LC_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6981_01 : ~halts (TM_from_str "1RB0RF_0RC---_0LD1LE_1LE0RA_1LG1RA_1RE0RE_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_0RD1RE_1RE0LA_1RG1LA_1LE0LE_1LA0RC") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6981_02 : ~halts (TM_from_str "1RB0RF_1LC1RB_0LD1LC_1RE0LF_1RA1RG_1RD1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LB_0RD1RC_1LE0RF_1LA1LG_1LD1RE_---0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6981_03 : ~halts (TM_from_str "1RB0RF_1LC1RE_0RD0LD_1RA1LD_0RC---_0LG1RF_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_0LD0RD_1LA1RD_0LC---_0RG1LF_1RA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6981_04 : ~halts (TM_from_str "1RB0RF_1RC0RC_0LD0RD_0RA1LE_1LF0LE_0LD0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LC_0RD0LD_0LA1RE_1RF0RE_0RD0RG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6981_05 : ~halts (TM_from_str "1RB0RG_0LC0LA_1LD1LC_1RE0LB_1LG1RF_---1RE_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RA_1RD1RC_1LE0RB_1RG1LF_---1LE_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6981_06 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1RC_0LE1RA_1RB1LF_1RB0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LD_1RD1LC_0RE1LA_1LB1RF_1LB0RB_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6981_07 : ~halts (TM_from_str "1RB0RG_1RC1LC_0RD0LA_1LE1RF_0LF1LE_0RA0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RC_0LD0RA_1RE1LF_0RF1RE_0LA0RE_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6981_08 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LD1LB_1RD0LB_0RA0RF_1RG1RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RD1RB_1LD0RB_0LA0LF_1LG1LC_---1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6981_09 : ~halts (TM_from_str "1RB1LA_1RC1RF_0RD0RC_1LE1RD_1RA0LA_---1RG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_0LD0LC_1RE1LD_1LA0RA_---1LG_1LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6981_10 : ~halts (TM_from_str "1RB1LB_0LC1LD_0RA1LC_0RE1RD_1RF1RG_0RG---_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC1RD_0LA1RC_0LE1LD_1LF1LG_0LG---_1LB0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6981_11 : ~halts (TM_from_str "1RB1LB_0RC0LD_1LD0RA_1LE1LG_0LF1LE_1RA---_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RD_1RD0LA_1RE1RG_0RF1RE_1LA---_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6981_12 : ~halts (TM_from_str "1RB1LB_1RC1LF_0RD0LF_0LE0RE_1LA0LG_0RD0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RF_0LD0RF_0RE0LE_1RA0RG_0LD0LA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6981_13 : ~halts (TM_from_str "1RB1LC_0RC0RB_1LD0RG_0RA0LE_1LF---_0LA1LE_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LB_1RD0LG_0LA0RE_1RF---_0RA1RE_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6981_14 : ~halts (TM_from_str "1RB1LE_1LC1LB_1LD0LB_0RA1RG_0RF1RD_---1RD_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RB_1RD0RB_0LA1LG_0LF1LD_---1LD_1RC1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6981_15 : ~halts (TM_from_str "1RB1LE_1LC1RA_0LD1LB_1RA0LB_0LD0RF_0RG1RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LA_0RD1RB_1LA0RB_0RD0LF_0LG1LE_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6981_16 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LD1LC_1RA0LC_1LD1RE_1RE0RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RD1RC_1LA0RC_1RD1LE_1LE0LG_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6981_17 : ~halts (TM_from_str "1RB1LF_1RC0RB_1LD1LA_---1RE_1RG0LF_0LE1LE_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LB_1RD1RA_---1LE_1LG0RF_0RE1RE_1RC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6981_18 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0LF_1LE1LD_0RA0LC_1RG0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0RF_1RE1RD_0LA0RC_1LG0LA_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6981_19 : ~halts (TM_from_str "1RB1LG_1LC0LA_1RF1RD_1RC1LE_---0LB_0RA0RD_0LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_1LF1LD_1LC1RE_---0RB_0LA0LD_0RE1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6981_20 : ~halts (TM_from_str "1RB1RA_0RC0LB_0RD0RA_0RE0RG_1LE1LF_0LA0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RB_0LD0LA_0LE0LG_1RE1RF_0RA0RA_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6981_21 : ~halts (TM_from_str "1RB1RA_0RC0RA_1LD1RD_1LE1LF_1RA0LC_---1RG_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LA_1RD1LD_1RE1RF_1LA0RC_---1LG_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6981_22 : ~halts (TM_from_str "1RB1RA_0RC1RF_0LD1LC_0LE0RF_1LA1LC_0RA0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LF_0RD1RC_0RE0LF_1RA1RC_0LA0LG_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6981_23 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RA1RD_0LF0RE_---0RF_0RB1LG_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LA1LD_0RF0LE_---0LF_0LB1RG_0LG0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6981_24 : ~halts (TM_from_str "1RB1RA_1RC0RC_1LD0LA_1RF0LE_0RC0LD_1RG0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LC_1RD0RA_1LF0RE_0LC0RD_1LG0LE_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
