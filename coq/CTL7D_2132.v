(* CTL7D_2132.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2132) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2132_00 : ~halts (TM_from_str "1RB1LE_1LC0LG_1RA1LD_1LB1LC_---0LF_1RA0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RG_1LA1RD_1RB1RC_---0RF_1LA0RA_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2132_01 : ~halts (TM_from_str "1RB1LE_1LC0LG_1RA1LD_1LB1LG_---0LF_1RA0LA_0LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RG_1LA1RD_1RB1RG_---0RF_1LA0RA_0RF0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2132_02 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LA1LD_1RE0LG_---1RF_0LA1RA_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_0RA1RD_1LE0RG_---1LF_0RA1LA_0RC1RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2132_03 : ~halts (TM_from_str "1RB1LE_1LC0RG_0RA1RD_1RB1LA_1RF1LA_---0LD_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_0LA1LD_1LB1RA_1LF1RA_---0RD_1LC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2132_04 : ~halts (TM_from_str "1RB1LE_1LC1LE_1LA0RD_1RC1LD_1LF0LG_---1RA_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RE_1RA0LD_1LC1RD_1RF0RG_---1LA_1RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2132_05 : ~halts (TM_from_str "1RB1LE_1LC1LG_1RD0LC_0LE0RE_1RD1RF_1LA1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RG_1LD0RC_0RE0LE_1LD1LF_1RA1LA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2132_06 : ~halts (TM_from_str "1RB1LE_1LC1RB_---1LD_1LA0RA_1RD0LF_0LA1LG_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_---1RD_1RA0LA_1LD0RF_0RA1RG_1RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2132_07 : ~halts (TM_from_str "1RB1LE_1LC1RD_1LA1LB_0RF0LE_0LF0LB_0RA0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_1RA1RB_0LF0RE_0RF0RB_0LA0RG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2132_08 : ~halts (TM_from_str "1RB1LE_1RC---_1RD0RE_0LA0LG_0RF0LA_1RA1LG_0RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1LD0LE_0RA0RG_0LF0RA_1LA1RG_0LD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2132_09 : ~halts (TM_from_str "1RB1LE_1RC0LC_1RD1RF_0LE---_1LG1LA_0RB1RF_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_1LD1LF_0RE---_1RG1RA_0LB1LF_0LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2132_10 : ~halts (TM_from_str "1RB1LE_1RC0LE_0RD0LC_1RE1RF_1LC1LA_---0RG_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RE_0LD0RC_1LE1LF_1RC1RA_---0LG_1LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2132_11 : ~halts (TM_from_str "1RB1LE_1RC0LF_0LD1RG_0RA1LD_0LF1LA_0LD0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_0RD1LG_0LA1RD_0RF1RA_0RD0RA_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2132_12 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD1RA_1LD0RA_0LF0LG_---0LG_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD1LA_1RD0LA_0RF0RG_---0RG_1RC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2132_13 : ~halts (TM_from_str "1RB1LE_1RC0RD_1LD1RG_1LF0LA_0LD0RA_1RF0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LD_1RD1LG_1RF0RA_0RD0LA_1LF0RE_0RB---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2132_14 : ~halts (TM_from_str "1RB1LE_1RC0RF_1LD1RG_1LA0LA_1RA0LD_0LA---_0RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LF_1RD1LG_1RA0RA_1LA0RD_0RA---_0LG0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2132_15 : ~halts (TM_from_str "1RB1LE_1RC0RG_1LD0LE_1RF1RA_0LC0LC_0RC0RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LG_1RD0RE_1LF1LA_0RC0RC_0LC0LD_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2132_16 : ~halts (TM_from_str "1RB1LE_1RC1LA_1LD0RF_0RB0LA_1LB1LG_0LG0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RA_1RD0LF_0LB0RA_1RB1RG_0RG0LD_1RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2132_17 : ~halts (TM_from_str "1RB1LE_1RC1LD_0RD0RG_1LA0LA_0LF0RA_1RC0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RD_0LD0LG_1RA0RA_0RF0LA_1LC0RD_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2132_18 : ~halts (TM_from_str "1RB1LE_1RC1RA_1LD0LF_1RG0RA_0LC---_0LC0LC_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LA_1RD0RF_1LG0LA_0RC---_0RC0RC_0LC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2132_19 : ~halts (TM_from_str "1RB1LE_1RC1RB_0RD1RF_1RE0RG_1LA0LF_1RA0LE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_0LD1LF_1LE0LG_1RA0RF_1LA0RE_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2132_20 : ~halts (TM_from_str "1RB1LE_1RC1RB_1LD1LB_---0LA_1LF0LD_0LG0LF_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LB_1RD1RB_---0RA_1RF0RD_0RG0RF_1LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2132_21 : ~halts (TM_from_str "1RB1LE_1RC1RD_0RD0LA_1LB1RB_---1LF_1LG0LF_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1LD_0LD0RA_1RB1LB_---1RF_1RG0RF_1RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2132_22 : ~halts (TM_from_str "1RB1LF_0LC0LG_1LD1LC_0RE0LA_0RA1RE_0LB0LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RG_1RD1RC_0LE0RA_0LA1LE_0RB0RE_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2132_23 : ~halts (TM_from_str "1RB1LF_0LC0RA_---1LD_1LE1RA_1RD0LB_0RD0LG_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LA_---1RD_1RE1LA_1LD0RB_0LD0RG_0RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2132_24 : ~halts (TM_from_str "1RB1LF_0LC0RA_0RE0RD_1LB---_0LF1RA_1RC0LG_1RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LA_0LE0LD_1RB---_0RF1LA_1LC0RG_1LG0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
