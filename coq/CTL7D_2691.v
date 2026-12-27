(* CTL7D_2691.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2691) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2691_00 : ~halts (TM_from_str "1RB1LF_0RC0RA_1LD1RG_1LE0LE_1RB0LD_0RD---_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LA_1RD1LG_1RE0RE_1LB0RD_0LD---_0LF0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2691_01 : ~halts (TM_from_str "1RB1LF_0RC1RB_1LD0RA_0RE---_1LG1LF_0LE0LC_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1RD0LA_0LE---_1RG1RF_0RE0RC_1RA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2691_02 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LD0RA_1RB1LE_1RF0LE_1RC1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_1RD0LA_1LB1RE_1LF0RE_1LC1LG_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2691_03 : ~halts (TM_from_str "1RB1LF_0RC1RG_0RD1RE_1LE0LA_1RA1RD_0LE0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_0LD1LE_1RE0RA_1LA1LD_0RE0RD_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2691_04 : ~halts (TM_from_str "1RB1LF_1LC0LE_0LD1LC_1RA0LA_---0RD_0LG0RC_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_0RD1RC_1LA0RA_---0LD_0RG0LC_0LG0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2691_05 : ~halts (TM_from_str "1RB1LF_1LC0LE_1RD0LB_1RA0RC_0LG1LB_1LD1LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_1LD0RB_1LA0LC_0RG1RB_1RD1RD_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2691_06 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LE1LD_0LB1LA_0RA0LC_1RG---_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1RE1RD_0RB1RA_0LA0RC_1LG---_1LE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2691_07 : ~halts (TM_from_str "1RB1LF_1LC1RC_1LE0LD_0RA1LG_1LF1LE_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LC_1RE0RD_0LA1RG_1RF1RE_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2691_08 : ~halts (TM_from_str "1RB1LF_1LC1RD_0RE1LA_0RG0RC_0LF---_1LA0LC_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_0LE1RA_0LG0LC_0RF---_1RA0RC_1LC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2691_09 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LG0LD_1RA0LF_1LD---_1RD0LC_1RG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_0RG0RD_1LA0RF_1RD---_1LD0RC_1LG0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2691_10 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LA0LD_1RA1LE_0RB1LC_1LG0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RA0RD_1LA1RE_0LB1RC_1RG0RC_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2691_11 : ~halts (TM_from_str "1RB1LF_1LC1RF_---1LD_1RE0LF_1RB0RB_1RG0LD_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LF_---1RD_1LE0RF_1LB0LB_1LG0RD_1LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2691_12 : ~halts (TM_from_str "1RB1LF_1RC0RF_1RD---_1LE0LD_1LA1LD_1LG0RG_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LF_1LD---_1RE0RD_1RA1RD_1RG0LG_0LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2691_13 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD1RE_0RE0LC_1RA0RD_0LA1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD1LE_0LE0RC_1LA0LD_0RA1RA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2691_14 : ~halts (TM_from_str "1RB1LF_1RC1LA_0RD1RC_0LE1RG_1LA0LA_0LB1LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RA_0LD1LC_0RE1LG_1RA0RA_0RB1RE_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2691_15 : ~halts (TM_from_str "1RB1LF_1RC1LE_1RD0RG_0RE---_1LA1RE_1LB0LA_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_1LD0LG_0LE---_1RA1LE_1RB0RA_1RF0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2691_16 : ~halts (TM_from_str "1RB1LF_1RC1RC_0RD1LA_1RE1LD_1LF0RF_1RG0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_0LD1RA_1LE1RD_1RF0LF_1LG0RD_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2691_17 : ~halts (TM_from_str "1RB1LF_1RC1RF_1LD0LG_1LE1LD_1RA0LE_0RE0RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1RD0RG_1RE1RD_1LA0RE_0LE0LE_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2691_18 : ~halts (TM_from_str "1RB1LF_1RC1RG_0RD0RE_1RE0LF_0LA1RB_1LD0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_0LD0LE_1LE0RF_0RA1LB_1RD0RD_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2691_19 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD1RF_0LE0LD_1RE1LC_0RC0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1RD1LF_0RE0RD_1LE1RC_0LC0LA_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2691_20 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LA0LD_1LB1RB_0RF0LE_1LD1RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LE_1RA0RD_1RB1LB_0LF0RE_1RD1LF_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2691_21 : ~halts (TM_from_str "1RB1LG_0LC1LD_---1RD_0RE1RC_1RF0RG_1LA1LA_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RD_---1LD_0LE1LC_1LF0LG_1RA1RA_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2691_22 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LA0RF_1LA1LE_---0LA_1RD1LF_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RD_1RA0LF_1RA1RE_---0RA_1LD1RF_1RF1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2691_23 : ~halts (TM_from_str "1RB1LG_0RC0LE_1LD1RF_1LB0LA_1LC---_1RD0RF_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_1RD1LF_1RB0RA_1RC---_1LD0LF_1RG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2691_24 : ~halts (TM_from_str "1RB1LG_1LC0LE_---1LD_1LA0LG_1RF0LF_1RD1LB_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_---1RD_1RA0RG_1LF0RF_1LD1RB_1LF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
