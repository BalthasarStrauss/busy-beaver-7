(* CTL7D_821.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 821) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_821_00 : ~halts (TM_from_str "1RB1LA_0LC0RG_---1LD_0LE1LC_1RF1LE_1RA0LC_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LG_---1RD_0RE1RC_1LF1RE_1LA0RC_1LF1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_821_01 : ~halts (TM_from_str "1RB1LA_0LC0RG_1LG1RD_0RE---_0RF1RA_0RC0LB_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LG_1RG1LD_0LE---_0LF1LA_0LC0RB_1RG0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_821_02 : ~halts (TM_from_str "1RB1LA_0LC1LB_0RC1LD_1RE0LA_1RF0RD_1RG1RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RB_0LC1RD_1LE0RA_1LF0LD_1LG1LE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_821_03 : ~halts (TM_from_str "1RB1LA_0LC1LB_0RE1LD_1RE0LA_1RF0RD_1RG1RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RB_0LE1RD_1LE0RA_1LF0LD_1LG1LE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_821_04 : ~halts (TM_from_str "1RB1LA_0LC1LC_---1LD_0RE0LG_1RF1LE_1LA0RE_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RC_---1RD_0LE0RG_1LF1RE_1RA0LE_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_821_05 : ~halts (TM_from_str "1RB1LA_0LC1LD_0LD1LA_1LG1RE_0RD1LF_---0LG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RD_0RD1RA_1RG1LE_0LD1RF_---0RG_1LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_821_06 : ~halts (TM_from_str "1RB1LA_0LC1LD_1LA0LB_---0LE_1RF0LF_0RG1LD_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RD_1RA0RB_---0RE_1LF0RF_0LG1RD_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_821_07 : ~halts (TM_from_str "1RB1LA_0LC1LD_1LA1LA_---0LE_1RF0LF_0RG1LD_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RD_1RA1RA_---0RE_1LF0RF_0LG1RD_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_821_08 : ~halts (TM_from_str "1RB1LA_0LC1LD_1RA1LA_---0LE_1RF0LF_0RG1LD_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RD_1LA1RA_---0RE_1LF0RF_0LG1RD_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_821_09 : ~halts (TM_from_str "1RB1LA_0LC1LD_1RC1LA_---0LE_1RF0LF_0RG1LD_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RD_1LC1RA_---0RE_1LF0RF_0LG1RD_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_821_10 : ~halts (TM_from_str "1RB1LA_0LC1LE_1LA0LD_0LC0RF_---0LF_1RG0LG_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RE_1RA0RD_0RC0LF_---0RF_1LG0RG_1LC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_821_11 : ~halts (TM_from_str "1RB1LA_0LC1LE_1LA0LD_0RC0RF_---0LF_1RG0LG_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RE_1RA0RD_0LC0LF_---0RF_1LG0RG_1LC1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_821_12 : ~halts (TM_from_str "1RB1LA_0LC1LE_1RD1LC_1LA0RC_---1LF_1RD0LG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RE_1LD1RC_1RA0LC_---1RF_1LD0RG_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_821_13 : ~halts (TM_from_str "1RB1LA_0LC1LE_1RG1LD_1RA0RF_---0LF_1RC1LB_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RE_1LG1RD_1LA0LF_---0RF_1LC1RB_1LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_821_14 : ~halts (TM_from_str "1RB1LA_0LC1LF_1RD1LD_1RE1RG_0RF0RC_0LB1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RF_1LD1RD_1LE1LG_0LF0LC_0RB1RB_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_821_15 : ~halts (TM_from_str "1RB1LA_0LC1RC_1LE1RD_1RE0LE_1RF0RE_1LG1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LC_1RE1LD_1LE0RE_1LF0LE_1RG1RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_821_16 : ~halts (TM_from_str "1RB1LA_0LC1RC_1RE1LD_1LC0LF_1RG0LA_0RA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LC_1LE1RD_1RC0RF_1LG0RA_0LA0RE_0LF---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_821_17 : ~halts (TM_from_str "1RB1LA_0LC1RE_0RD1LD_1RA0LF_0RG1RC_1LC0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LE_0LD1RD_1LA0RF_0LG1LC_1RC0RC_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_821_18 : ~halts (TM_from_str "1RB1LA_0LC1RF_1LE1LD_1LE0LB_1RF0LG_1LC0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LF_1RE1RD_1RE0RB_1LF0RG_1RC0LA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_821_19 : ~halts (TM_from_str "1RB1LA_0LC1RG_1LA0LD_0RE0LE_1LF1LC_0LC---_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LG_1RA0RD_0LE0RE_1RF1RC_0RC---_0LB0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_821_20 : ~halts (TM_from_str "1RB1LA_0RC0LB_0LD---_1LE0LA_0RF1RA_1LC0RG_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RB_0RD---_1RE0RA_0LF1LA_1RC0LG_1LE1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_821_21 : ~halts (TM_from_str "1RB1LA_0RC0LB_1LD0LE_0LA---_1RF0RC_1RG0RD_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RB_1RD0RE_0RA---_1LF0LC_1LG0LD_1LE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_821_22 : ~halts (TM_from_str "1RB1LA_0RC0LB_1LD0LE_0LA---_1RF0RC_1RG1RD_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RB_1RD0RE_0RA---_1LF0LC_1LG1LD_1LE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_821_23 : ~halts (TM_from_str "1RB1LA_0RC0LB_1RD---_1LE1LD_1RF0LD_1RA1RG_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RB_1LD---_1RE1RD_1LF0RD_1LA1LG_1LF0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_821_24 : ~halts (TM_from_str "1RB1LA_0RC0LB_1RD0RE_1LC0RF_---1LD_0LA1RG_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RB_1LD0LE_1RC0LF_---1RD_0RA1LG_1LD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
