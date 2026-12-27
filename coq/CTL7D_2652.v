(* CTL7D_2652.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2652) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2652_00 : ~halts (TM_from_str "1RB1LD_1LC0RF_0RD0LC_1LE1LG_1RB0LA_1LA1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_0LD0RC_1RE1RG_1LB0RA_1RA1LF_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2652_01 : ~halts (TM_from_str "1RB1LD_1LC0RG_0LD0LC_1RE1LC_1RF0RE_0RA0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_0RD0RC_1LE1RC_1LF0LE_0LA0RD_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2652_02 : ~halts (TM_from_str "1RB1LD_1LC1LB_0RG0LD_1RE1LG_1RF1LE_---1RC_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_0LG0RD_1LE1RG_1LF1RE_---1LC_1RA0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2652_03 : ~halts (TM_from_str "1RB1LD_1LC1LC_1RE1LD_0LC1LA_0RF0RG_---1RE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RC_1LE1RD_0RC1RA_0LF0LG_---1LE_0RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2652_04 : ~halts (TM_from_str "1RB1LD_1LC1LE_---1RD_1LA0LA_0LA1RF_0RC1RG_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RE_---1LD_1RA0RA_0RA1LF_0LC1LG_0LE1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2652_05 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1RF0LC_0LF1LG_1RF0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_1LF0RC_0RF1RG_1LF0LA_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2652_06 : ~halts (TM_from_str "1RB1LD_1LC1RE_1RB0LD_1RA0LA_1RF0RG_1RB0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1LB0RD_1LA0RA_1LF0LG_1LB0LG_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2652_07 : ~halts (TM_from_str "1RB1LD_1LC1RG_1LE1RA_---0RE_0LF1LE_1RG0LG_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_1RE1LA_---0LE_0RF1RE_1LG0RG_0LB1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2652_08 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0RG_1LE0RF_0LA1LE_1RG0LB_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0LD0LG_1RE0LF_0RA1RE_1LG0RB_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2652_09 : ~halts (TM_from_str "1RB1LD_1RC0LE_0RD1RD_1LB1RC_---1LF_0LG1RB_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_0LD1LD_1RB1LC_---1RF_0RG1LB_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2652_10 : ~halts (TM_from_str "1RB1LD_1RC0LF_0RD0RE_1LB0LA_1LE1RA_---1LG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_0LD0LE_1RB0RA_1RE1LA_---1RG_1LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2652_11 : ~halts (TM_from_str "1RB1LD_1RC0LG_1LD0RE_1LB1LD_1RC0RF_0LA1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_1RD0LE_1RB1RD_1LC0LF_0RA1RF_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2652_12 : ~halts (TM_from_str "1RB1LD_1RC0LG_1RD---_1RE0LF_1LA0RA_0LB0LD_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_1LD---_1LE0RF_1RA0LA_0RB0RD_1LE1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2652_13 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RB_0LA0LE_0LF0LC_0RA1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LB_0RA0RE_0RF0RC_0LA1RG_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2652_14 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RB_0LA0LE_0LF0LC_1LB0LG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LB_0RA0RE_0RF0RC_1RB0RG_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2652_15 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LA_1LE0LB_1LC1LG_0RD1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RA_1RE0RB_1RC1RG_0LD1LB_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2652_16 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LC_---0LE_1LC0LG_0RE1LA_1RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RC_---0RE_1RC0RG_0LE1RA_1LF1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2652_17 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RB_1LE1LD_1RC0LG_0LA1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LB_1RE1RD_1LC0RG_0RA1RF_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2652_18 : ~halts (TM_from_str "1RB1LD_1RC0RG_1RD---_1LE1RG_1LF0LE_1LA1RG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1LD---_1RE1LG_1RF0RE_1RA1LG_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2652_19 : ~halts (TM_from_str "1RB1LD_1RC1LB_1RD0RF_0RE0LB_1LF1RG_0LA1RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1LD0LF_0LE0RB_1RF1LG_0RA1LF_1LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2652_20 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RB_1LF0LE_1LA1LF_1LG0RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LB_1RF0RE_1RA1RF_1RG0LD_1LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2652_21 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RF_---1LE_1LC0LG_1RB1LG_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA1LF_---1RE_1RC0RG_1LB1RG_1RE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2652_22 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA0RE_1LA0LA_1RG0LF_1LF0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA0LE_1RA0RA_1LG0RF_1RF0LA_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2652_23 : ~halts (TM_from_str "1RB1LD_1RC1RE_1LA1RC_0LC0LA_1LE1RF_0RG0RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1RA1LC_0RC0RA_1RE1LF_0LG0LB_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2652_24 : ~halts (TM_from_str "1RB1LD_1RC1RE_1RD---_1RE0LF_1LA1RG_0LB0LD_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_1LD---_1LE0RF_1RA1LG_0RB0RD_0RG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
