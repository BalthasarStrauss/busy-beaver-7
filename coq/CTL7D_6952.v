(* CTL7D_6952.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6952) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6952_00 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LC1LD_1RG1RB_---0RF_0RC0LC_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RC1RD_1LG1LB_---0LF_0LC0RC_1LC0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6952_01 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RF0LD_1RE0LC_0RD---_0RB1LG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1LF0RD_1LE0RC_0LD---_0LB1RG_1LA1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6952_02 : ~halts (TM_from_str "1RB1RE_1LC0LG_0LC1LD_1RA0LF_0RE0RB_1LG0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RG_0RC1RD_1LA0RF_0LE0LB_1RG0RD_1LE---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6952_03 : ~halts (TM_from_str "1RB1RE_1LC1LB_1RD0LB_0RA1RE_0LF1RF_0RG1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1LD0RB_0LA1LE_0RF1LF_0LG1LD_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6952_04 : ~halts (TM_from_str "1RB1RE_1LC1LB_1RD0LB_0RD1RE_0RA1RF_0RG1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1LD0RB_0LD1LE_0LA1LF_0LG1LD_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6952_05 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RF0LD_1RE0LC_0RD0RG_1RG---_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1LF0RD_1LE0RC_0LD0LG_1LG---_1RA0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6952_06 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LC1LA_0RD0RB_---0RF_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_0RC1RA_0LD0LB_---0LF_0RF1RG_0RA0RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6952_07 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LC1LA_1RC1RD_0LG0RF_---0RG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RC1RA_1LC1LD_0RG0LF_---0LG_0LC0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6952_08 : ~halts (TM_from_str "1RB1RE_1LC1RF_1RA0LD_1LC1LD_0RA1RB_0RG1RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1LA0RD_1RC1RD_0LA1LB_0LG1LE_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6952_09 : ~halts (TM_from_str "1RB1RE_1RC0LB_0RD0RA_1LD1LB_1RF1RB_1RC0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RB_0LD0LA_1RD1RB_1LF1LB_1LC0LG_---0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6952_10 : ~halts (TM_from_str "1RB1RE_1RC0LE_1LD1LF_1RG1LB_1LF1RD_1LC0RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RE_1RD1RF_1LG1RB_1RF1LD_1RC0LC_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6952_11 : ~halts (TM_from_str "1RB1RE_1RC1RF_0LD0RD_0RG0LA_1LF---_1RA0LF_0RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LF_0RD0LD_0LG0RA_1RF---_1LA0RF_0LB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6952_12 : ~halts (TM_from_str "1RB1RF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_0LG0RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_0RG0LB_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6952_13 : ~halts (TM_from_str "1RB1RF_0LC0LE_1LF1LD_1RB---_1LC1LB_0RG0LA_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RE_1RF1RD_1LB---_1RC1RB_0LG0RA_0LA1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6952_14 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RA_1LE1LC_1RA1LF_0LG0RA_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LA_1RE1RC_1LA1RF_0RG0LA_1LC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6952_15 : ~halts (TM_from_str "1RB1RF_1LC0LB_1RD1LA_1RF1RE_0RD---_0RG0RC_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_1LD1RA_1LF1LE_0LD---_0LG0LC_0LA1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6952_16 : ~halts (TM_from_str "1RB1RF_1LC0LC_1RE0LD_1RE1LC_1RA1LA_0RB0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_1LE0RD_1LE1RC_1LA1RA_0LB0LG_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6952_17 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RF0LD_1LE1LA_1LF0LF_0RB0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LF0RD_1RE1RA_1RF0RF_0LB0RG_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6952_18 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LG0LD_1RE1LD_1RA0RB_1RD1RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_0RG0RD_1LE1RD_1LA0LB_1LD1LA_---1RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6952_19 : ~halts (TM_from_str "1RB1RF_1RC0RD_0LD---_0RA1LE_0LD1LE_0RA1RG_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LD_0RD---_0LA1RE_0RD1RE_0LA1LG_1LD0RE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6952_20 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RE_1LE0LD_0RE1RA_1RG---_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_1RB0LE_1RE0RD_0LE1LA_1LG---_1LG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6952_21 : ~halts (TM_from_str "1RB1RG_0LC0LE_0RC1LD_1LA0LD_1LC0RF_1RA---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_0LC1RD_1RA0RD_1RC0LF_1LA---_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6952_22 : ~halts (TM_from_str "1RB1RG_0LC1LD_1LF0RD_1LA0RE_0RA1RC_1RG0LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RD_1RF0LD_1RA0LE_0LA1LC_1LG0RB_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6952_23 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LD---_1RE0LF_0RA1LF_0LE1LF_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_1RD---_1LE0RF_0LA1RF_0RE1RF_0LA1LD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6952_24 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RB_0LE0RA_0RA0LC_1RC---_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD1LB_0RE0LA_0LA0RC_1LC---_1RE0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
