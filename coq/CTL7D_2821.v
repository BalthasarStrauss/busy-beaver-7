(* CTL7D_2821.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2821) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2821_00 : ~halts (TM_from_str "1RB0RC_0RC1LB_0LD1LE_1LA1RF_1RF0LF_0RD1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RB_0RD1RE_1RA1LF_1LF0RF_0LD1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2821_01 : ~halts (TM_from_str "1RB0RC_1LA---_0LD1LC_1RE0LE_1RF1LA_1LC1LG_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_0RD1RC_1LE0RE_1LF1RA_1RC1RG_0LA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2821_02 : ~halts (TM_from_str "1RB0RC_1LA---_0LD1LC_1RE1LG_0RF0LB_1LG0RC_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA---_0RD1RC_1LE1RG_0LF0RB_1RG0LC_1LC0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2821_03 : ~halts (TM_from_str "1RB0RC_1LA0RD_0LD1LC_1RE0LE_1RF0LG_1LC0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LD_0RD1RC_1LE0RE_1LF0RG_1RC0RB_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2821_04 : ~halts (TM_from_str "1RB0RC_1LA1LC_1LG0LD_1LE0LB_1RF1LE_1LB0RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RC_1RG0RD_1RE0RB_1LF1RE_1RB0LE_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2821_05 : ~halts (TM_from_str "1RB0RC_1LA1LF_0LD1LC_1RE0LE_0RB0LG_0RA1RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RF_0RD1RC_1LE0RE_0LB0RG_0LA1LC_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2821_06 : ~halts (TM_from_str "1RB0RC_1LA1RE_1LD1LC_1LA0LC_---1RF_1LD0RG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LE_1RD1RC_1RA0RC_---1LF_1RD0LG_1RG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2821_07 : ~halts (TM_from_str "1RB0RC_1LC0LB_1LD0LB_0RE---_0RF1RE_1RG0RB_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RB_1RD0RB_0LE---_0LF1LE_1LG0LB_1LA0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2821_08 : ~halts (TM_from_str "1RB0RC_1LC0LB_1RE1LD_1RA1RF_0RD1RE_---1LG_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RB_1LE1RD_1LA1LF_0LD1LE_---1RG_1RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2821_09 : ~halts (TM_from_str "1RB0RC_1LC0LF_1RD0LB_1RE0RC_1RA1RG_1RF1LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RF_1LD0RB_1LE0LC_1LA1LG_1LF1RB_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2821_10 : ~halts (TM_from_str "1RB0RC_1LC0RA_1RE0LD_0LC1LA_0RF---_1RG0LG_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_1LE0RD_0RC1RA_0LF---_1LG0RG_1LF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2821_11 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LD0LB_0LE1LD_1RF1LG_0RA1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_0RD0RB_0RE1RD_1LF1RG_0LA1LB_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2821_12 : ~halts (TM_from_str "1RB0RC_1LC1LC_1RF0LD_1LE---_0LC0LG_0RA1LF_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RC_1LF0RD_1RE---_0RC0RG_0LA1RF_1LE1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2821_13 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RA1LD_1RE0LG_0RA1LF_---0LC_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1LA1RD_1LE0RG_0LA1RF_---0RC_0RE0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2821_14 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RA1LD_0RE1LF_1RA0LB_1LG0LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_1LA1RD_0LE1RF_1LA0RB_1RG0RC_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2821_15 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RE1LD_0LC0LG_0RA1LF_0LA1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_1LE1RD_0RC0RG_0LA1RF_0RA1RF_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2821_16 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RA0LD_0LE0LF_1RC1RG_1RE1LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_1LA0RD_0RE0RF_1LC1LG_1LE1RD_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2821_17 : ~halts (TM_from_str "1RB0RC_1LC1RF_1RA0LD_1RE0LE_1RB0LB_0RG---_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_1LA0RD_1LE0RE_1LB0RB_0LG---_0RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2821_18 : ~halts (TM_from_str "1RB0RC_1RC---_1LD0LF_0LB1LE_0LF0LA_1RF0RG_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD0RF_0RB1RE_0RF0RA_1LF0LG_0RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2821_19 : ~halts (TM_from_str "1RB0RC_1RC0LC_1RD0LB_1LC0RE_1LF---_1RG0LC_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RC_1LD0RB_1RC0LE_1RF---_1LG0RC_1LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2821_20 : ~halts (TM_from_str "1RB0RC_1RC0LF_1LD1RA_1RB1LE_1RA0LD_---1LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RF_1RD1LA_1LB1RE_1LA0RD_---1RG_0RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2821_21 : ~halts (TM_from_str "1RB0RD_0LC1RF_0LD1LC_1RE0LD_1RA0LA_1RG0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LF_0RD1RC_1LE0RD_1LA0RA_1LG0RD_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2821_22 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1LD_1LE1RE_1RA1RF_1LG0LF_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1RD1RD_1RE1LE_1LA1LF_1RG0RF_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2821_23 : ~halts (TM_from_str "1RB0RD_0RC---_1RD0LA_1LE1RE_1LF1RA_0LA0LG_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1LD0RA_1RE1LE_1RF1LA_0RA0RG_1RF0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2821_24 : ~halts (TM_from_str "1RB0RD_1LB0LC_1RD0LF_1LE1RF_0LA1RA_0RD0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RB0RC_1LD0RF_1RE1LF_0RA1LA_0LD0RG_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
