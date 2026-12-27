(* CTL7D_3620.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3620) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3620_00 : ~halts (TM_from_str "1RB0LG_0RC0LC_1RD0LA_0LE1RF_1LB1LE_1LA1RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RC_1LD0RA_0RE1LF_1RB1RE_1RA1LC_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3620_01 : ~halts (TM_from_str "1RB0LG_0RC0LF_0RD0RF_1LD0LE_0LA1RA_1RE0RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0RF_0LD0LF_1RD0RE_0RA1LA_1LE0LB_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3620_02 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD0RD_0RE1LG_1LF---_1LG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD0LD_0LE1RG_1RF---_1RG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3620_03 : ~halts (TM_from_str "1RB0LG_0RC0RA_0LD1RF_1LE1LD_---0LF_1RB1RG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_0RD1LF_1RE1RD_---0RF_1LB1LG_1RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3620_04 : ~halts (TM_from_str "1RB0LG_0RC0RA_1LD0RF_0LE0RC_1LA0LF_0RD1LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LA_1RD0LF_0RE0LC_1RA0RF_0LD1RC_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3620_05 : ~halts (TM_from_str "1RB0LG_0RC0RD_1RD---_1RE1RA_1RF0RD_1RG0RA_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1LD---_1LE1LA_1LF0LD_1LG0LA_0RA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3620_06 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LC0RD_1LA0LE_1LD0RF_1LE0LD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1RC0LD_1RA0RE_1RD0LF_1RE0RD_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3620_07 : ~halts (TM_from_str "1RB0LG_0RC1RB_1LD1RB_0LE1LA_1RA0LF_1LE0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LB_1RD1LB_0RE1RA_1LA0RF_1RE0RC_---0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3620_08 : ~halts (TM_from_str "1RB0LG_0RC1RF_1LD1RB_1LE0LE_0LA0LD_1RB0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LF_1RD1LB_1RE0RE_0RA0RD_1LB0LA_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3620_09 : ~halts (TM_from_str "1RB0LG_0RC1RG_1LD0RB_1LE---_0LA0LF_0LD1LD_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LG_1RD0LB_1RE---_0RA0RF_0RD1RD_0LC0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3620_10 : ~halts (TM_from_str "1RB0LG_1LC---_1LD1LC_1RE0LG_1RB0RF_0RD1RF_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_1RD1RC_1LE0RG_1LB0LF_0LD1LF_0RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3620_11 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RA0RD_---1RE_0RF0RC_1LG0LF_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_0LA0LD_---1LE_0LF0LC_1RG0RF_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3620_12 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RB1LD_1LA0LA_1RC1RF_0RA1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1LB1RD_1RA0RA_1LC1LF_0LA1LB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3620_13 : ~halts (TM_from_str "1RB0LG_1LC0RF_0RE0LD_1LE1RF_1LA0LE_1RB0RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0LE0RD_1RE1LF_1RA0RE_1LB0LC_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3620_14 : ~halts (TM_from_str "1RB0LG_1LC1LD_1LE1RB_0LB1LB_0RF0RA_1RA1RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RD_1RE1LB_0RB1RB_0LF0LA_1LA1LE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3620_15 : ~halts (TM_from_str "1RB0LG_1LC1LE_0LD1LC_1RA0LA_0RE0RF_---1RA_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RE_0RD1RC_1LA0RA_0LE0LF_---1LA_0RE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3620_16 : ~halts (TM_from_str "1RB0LG_1LC1LG_0LE1RD_0RA1LE_0LF0LB_1RG---_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RG_0RE1LD_0LA1RE_0RF0RB_1LG---_1LD0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3620_17 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LE0RD_0RF1RC_1LA0LC_1RA1LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_1RE0LD_0LF1LC_1RA0RC_1LA1RB_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3620_18 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RF1RD_1LD0RE_0LC1RC_1LG---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_0LF1LD_1RD0LE_0RC1LC_1RG---_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3620_19 : ~halts (TM_from_str "1RB0LG_1LC1RF_0LA1LD_0LE0RA_0RF---_0RB0RD_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0RA1RD_0RE0LA_0LF---_0LB0LD_0RF1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3620_20 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1RG_1LE0LE_1RF0LD_0RA0RD_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD1LG_1RE0RE_1LF0RD_0LA0LD_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3620_21 : ~halts (TM_from_str "1RB0LG_1RC0LA_1RD0RB_1LE0RF_1LF0LE_0LA1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_1LD0LB_1RE0LF_1RF0RE_0RA1RF_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3620_22 : ~halts (TM_from_str "1RB0LG_1RC0LB_1LD1RC_0RB1LE_1RF1LA_---0RC_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RB_1RD1LC_0LB1RE_1LF1RA_---0LC_1RF1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3620_23 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD1RB_1RE0LD_1LF---_0LD1LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD1LB_1LE0RD_1RF---_0RD1RG_1RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3620_24 : ~halts (TM_from_str "1RB0LG_1RC0RE_1LD1RF_0LF1LE_1RC0LD_0RA1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_1RD1LF_0RF1RE_1LC0RD_0LA1LA_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
