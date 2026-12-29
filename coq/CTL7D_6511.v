(* CTL7D_6511.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6511) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6511_00 : ~halts (TM_from_str "1RB1LD_1RC1LG_0RD1RE_1LB1RC_1LF0RF_1RE0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RG_0LD1LE_1RB1LC_1RF0LF_1LE0RA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6511_01 : ~halts (TM_from_str "1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD1LG_1LD0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1LD1LF_1RA0RE_0RD1RG_1RD0LA_1RB---") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6511_02 : ~halts (TM_from_str "1RB1LE_0RC0RC_1RD0RD_1RE0LA_1LA1LF_1LG1RD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LC_1LD0LD_1LE0RA_1RA1RF_1RG1LD_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6511_03 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD1LA_1LE0LD_1RF1LD_0LC0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD1RA_1RE0RD_1LF1RD_0RC0LA_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6511_04 : ~halts (TM_from_str "1RB1LE_0RC1RC_1RD1RA_1LA0RC_1LF1RG_---0RD_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LC_1LD1LA_1RA0LC_1RF1LG_---0LD_1RD0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6511_05 : ~halts (TM_from_str "1RB1LE_1LC0RD_1RD0LC_1LE0RB_0LB0LF_1RE1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1LD0RC_1RE0LB_0RB0RF_1LE1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6511_06 : ~halts (TM_from_str "1RB1LE_1LC1RC_0RA0LD_1LB0RA_1LF---_0RF0LG_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LC_0LA0RD_1RB0LA_1RF---_0LF0RG_1RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6511_07 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD0LE_0RA1LC_0LD0RA_0RG---_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LF_0RD0RE_0LA1RC_0RD0LA_0LG---_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6511_08 : ~halts (TM_from_str "1RB1LF_1RC---_1RD1RE_1LC0LG_0RG0LA_1LC0LD_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD1LE_1RC0RG_0LG0RA_1RC0RD_1RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6511_09 : ~halts (TM_from_str "1RB1LF_1RC0LA_0LD1LE_1RF1LB_0LC1LC_0RG---_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RA_0RD1RE_1LF1RB_0RC1RC_0LG---_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6511_10 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD0LD_1LA0LD_1RA0RG_1LE0RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD0RD_1RA0RD_1LA0LG_1RE0LD_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6511_11 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD1LA_1RE0LC_1LC0RE_0LC0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1LD1RA_1LE0RC_1RC0LE_0RC0RE_1LD---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6511_12 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD1RF_0LE---_0LG1LF_1RC0LA_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_1LD1LF_0RE---_0RG1RF_1LC0RA_0RB1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6511_13 : ~halts (TM_from_str "1RB1LG_1LC0RE_1RF1LD_1LA1LD_0RC1RB_0LA---_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1LF1RD_1RA1RD_0LC1LB_0RA---_0RD1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6511_14 : ~halts (TM_from_str "1RB1LG_1LC0RF_---0LD_1LE0LB_1LA0RA_1RE1LF_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_---0RD_1RE0RB_1RA0LA_1LE1RF_0RA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6511_15 : ~halts (TM_from_str "1RB1LG_1RC0RC_1RD---_1RE0LF_1LF0RE_1RD1LA_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LC_1LD---_1LE0RF_1RF0LE_1LD1RA_0RE0RE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6511_16 : ~halts (TM_from_str "1RB1LG_1RC1RE_0RD1LB_1LB1RF_1LA0LF_1RC1LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LE_0LD1RB_1RB1LF_1RA0RF_1LC1RE_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6511_17 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA1LD_1RE0LG_0LC1LE_0RA0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0LA1RD_1LE0RG_0RC1RE_0LA0RF_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6511_18 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA1LD_1RE1LG_0LC1LE_0RA0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0LA1RD_1LE1RG_0RC1RE_0LA0RF_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6511_19 : ~halts (TM_from_str "1RB1RB_1RC---_1RD0RE_1LC0LF_1RF0LF_1LE1LG_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC---_1LD0LE_1RC0RF_1LF0RF_1RE1RG_0LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6511_20 : ~halts (TM_from_str "1RB1RB_1RC1RG_1LD1RA_0LF0RE_---1LC_0RA0LG_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LG_1RD1LA_0RF0LE_---1RC_0LA0RG_0RE0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6511_21 : ~halts (TM_from_str "1RB1RC_0LC0RG_0RE1LD_1LE0LD_1RA0RF_1LD0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LG_0LE1RD_1RE0RD_1LA0LF_1RD0LA_0LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6511_22 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RG0LD_0RF1LB_0LD0RF_1RA---_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_0LG0RD_0LF1RB_0RD0LF_1LA---_1RE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6511_23 : ~halts (TM_from_str "1RB1RC_1LA0LF_0RF0LD_1LA1LE_1LA0LD_1LB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RF_0LF0RD_1RA1RE_1RA0RD_1RB0LG_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6511_24 : ~halts (TM_from_str "1RB1RC_1LA1LD_0RF0LD_---0RE_0LF1RA_1LG0RB_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RD_0LF0RD_---0LE_0RF1LA_1RG0LB_1RA0RG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
