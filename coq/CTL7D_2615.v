(* CTL7D_2615.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2615) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2615_00 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LD1LA_0RA0LC_1RF0RG_0LG---_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_0RD1RA_0LA0RC_1LF0LG_0RG---_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2615_01 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LA0LD_1LC1LF_---1RB_0RF1RG_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RA0RD_1RC1RF_---1LB_0LF1LG_0RE0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2615_02 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LA0LD_0RE1LA_1LB---_0RG0RD_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RA0RD_0LE1RA_1RB---_0LG0LD_1RC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2615_03 : ~halts (TM_from_str "1RB1LC_1RC1RG_1RD0RE_1LA1RA_1RE0LF_1LD0RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LG_1LD0LE_1RA1LA_1LE0RF_1RD0LB_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2615_04 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LD0RA_0RG1LE_1RD0LF_1RA1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB1LC_1RD0LA_0LG1RE_1LD0RF_1LA1RF_---0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2615_05 : ~halts (TM_from_str "1RB1LD_0LC---_1RD0LD_1RE0LC_1RF0RG_1LA0RD_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_1LD0RD_1LE0RC_1LF0LG_1RA0LD_1LB1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2615_06 : ~halts (TM_from_str "1RB1LD_0LC1LB_0RD1LA_1RE1RG_1LD0RF_---1RC_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RB_0LD1RA_1LE1LG_1RD0LF_---1LC_0RF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2615_07 : ~halts (TM_from_str "1RB1LD_0RC1RB_0RD0LG_1LE1LA_1LF1LC_0LA---_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_0LD0RG_1RE1RA_1RF1RC_0RA---_1LF0LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2615_08 : ~halts (TM_from_str "1RB1LD_0RC1RE_0LD0RA_1LA0LF_1RG1RF_1LC0RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_0RD0LA_1RA0RF_1LG1LF_1RC0LC_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2615_09 : ~halts (TM_from_str "1RB1LD_1LB0LC_0RD1LG_1LE0RC_1LF---_1RC0LA_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB0RC_0LD1RG_1RE0LC_1RF---_1LC0RA_0RF1RG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2615_10 : ~halts (TM_from_str "1RB1LD_1LB1RC_0LE0RD_0LC0RE_0LF1LC_1RG1LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB1LC_0RE0LD_0RC0LE_0RF1RC_1LG1RG_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2615_11 : ~halts (TM_from_str "1RB1LD_1LC0LA_0LD0LC_0RE0LA_0LF1RG_1RD---_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RA_0RD0RC_0LE0RA_0RF1LG_1LD---_0LA1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2615_12 : ~halts (TM_from_str "1RB1LD_1LC0LC_1RD0LB_1RG1RE_1LE0RF_1LB1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RC_1LD0RB_1LG1LE_1RE0LF_1RB1LD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2615_13 : ~halts (TM_from_str "1RB1LD_1LC0LF_1LG0RD_1LA0LE_1LD1LC_0RE1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RF_1RG0LD_1RA0RE_1RD1RC_0LE1LF_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2615_14 : ~halts (TM_from_str "1RB1LD_1LC0LG_1RD0LB_0LA0RE_1RF---_1RG0RF_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RG_1LD0RB_0RA0LE_1LF---_1LG0LF_0LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2615_15 : ~halts (TM_from_str "1RB1LD_1LC0RF_0LE1RA_---1LB_1RA0LB_0LE0RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_0RE1LA_---1RB_1LA0RB_0RE0LG_0LA1LF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2615_16 : ~halts (TM_from_str "1RB1LD_1LC0RF_0RD0LB_1LA1LE_1RF0LF_1LG0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_0LD0RB_1RA1RE_1LF0RF_1RG0LC_1RA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2615_17 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LD0LD_0LE1LC_1RA1LC_0RG0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1RD0RD_0RE1RC_1LA1RC_0LG0LA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2615_18 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RG0RA_1RE0LE_0RB1LF_---0RG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_1LG0LA_1LE0RE_0LB1RF_---0LG_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2615_19 : ~halts (TM_from_str "1RB1LD_1LC1LB_1RA0LB_0RE1RE_0RG1RF_0RA1RD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RB_1LA0RB_0LE1LE_0LG1LF_0LA1LD_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2615_20 : ~halts (TM_from_str "1RB1LD_1LC1LE_---1RD_1LA0LA_0RC1LF_0RG1RF_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RE_---1LD_1RA0RA_0LC1RF_0LG1LF_0RA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2615_21 : ~halts (TM_from_str "1RB1LD_1LC1RE_0LF0LD_1RE0LA_0RB0RG_---1LB_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_0RF0RD_1LE0RA_0LB0LG_---1RB_1RG0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2615_22 : ~halts (TM_from_str "1RB1LD_1LC1RE_1RA0LB_0LF0RB_0RA0RC_---0LG_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1LA0RB_0RF0LB_0LA0LC_---0RG_1LE0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2615_23 : ~halts (TM_from_str "1RB1LD_1RC0LB_1LA1RG_1RE0LB_1RF0RF_0LA1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RB_1RA1LG_1LE0RB_1LF0LF_0RA1LE_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2615_24 : ~halts (TM_from_str "1RB1LD_1RC0LC_1LA1RE_0RB0LA_0RA0LF_1LG1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RC_1RA1LE_0LB0RA_0LA0RF_1RG1RE_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
