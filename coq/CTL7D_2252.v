(* CTL7D_2252.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2252) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2252_00 : ~halts (TM_from_str "1RB1LC_1LC1RE_1LF0LD_1RE0LE_0RB1LG_0LD1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LE_1RF0RD_1LE0RE_0LB1RG_0RD1RF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2252_01 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LA0LC_1RB0RE_1LF0RG_0LA---_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LD_1RA0RC_1LB0LE_1RF0LG_0RA---_1LD1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2252_02 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LA0LD_0LC0RA_1RF1RB_1RG---_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RA0RD_0RC0LA_1LF1LB_1LG---_0LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2252_03 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LA1RD_---0LA_0RA0RF_1RE0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RA1LD_---0RA_0LA0LF_1LE0RG_1RF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2252_04 : ~halts (TM_from_str "1RB1LC_1RC0RF_1LA0LD_0LE0LC_1RA0LG_0RA0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LF_1RA0RD_0RE0RC_1LA0RG_0LA0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2252_05 : ~halts (TM_from_str "1RB1LC_1RC1LG_1LD0RF_---0LE_0LF0LE_1LB1RF_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RG_1RD0LF_---0RE_0RF0RE_1RB1LF_0RB0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2252_06 : ~halts (TM_from_str "1RB1LC_1RC1RF_0LD0LA_0LF1LE_1LB1LA_1RB1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_0RD0RA_0RF1RE_1RB1RA_1LB1RG_---0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2252_07 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LD0LG_1RE1LA_1LD0RB_0RE1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RD0RG_1LE1RA_1RD0LB_0LE1LB_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2252_08 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LD1LE_1LA1RD_0LG0LA_0RD0LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RD1RE_1RA1LD_0RG0RA_0LD0RF_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2252_09 : ~halts (TM_from_str "1RB1LD_0LB0RC_1LD1LE_1LA0LC_1LF0RD_---0RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB0LC_1RD1RE_1RA0RC_1RF0LD_---0LG_0LC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2252_10 : ~halts (TM_from_str "1RB1LD_0LC0RC_1LA1RC_1LB1LE_1RF0LA_1LA0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1RA1LC_1RB1RE_1LF0RA_1RA0RG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2252_11 : ~halts (TM_from_str "1RB1LD_0LC0RC_1RB1RD_1LA0RE_1RC0LF_0LG---_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1LB1LD_1RA0LE_1LC0RF_0RG---_0LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2252_12 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1LD_0LE---_1LB0LC_0RG1RB_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_1RA1RD_0RE---_1RB0RC_0LG1LB_1RB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2252_13 : ~halts (TM_from_str "1RB1LD_0LC1RE_0RA1RD_1LA0LA_0RB0RF_0RG0LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_0LA1LD_1RA0RA_0LB0LF_0LG0RC_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2252_14 : ~halts (TM_from_str "1RB1LD_0LC1RE_0RA1RD_1LA0LA_0RB0RF_0RG1RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_0LA1LD_1RA0RA_0LB0LF_0LG1LB_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2252_15 : ~halts (TM_from_str "1RB1LD_0LC1RE_1LD1LD_1LA0RF_0RG1RF_0RB1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_1RD1RD_1RA0LF_0LG1LF_0LB1RB_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2252_16 : ~halts (TM_from_str "1RB1LD_0LC1RE_1RB1LD_1LA0LC_0RG1LF_0RB1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_1LB1RD_1RA0RC_0LG1RF_0LB1LF_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2252_17 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0RF_1LE0LC_0LF1RF_1RG1LA_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1RD0LF_1RE0RC_0RF1LF_1LG1RA_1LE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2252_18 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LA1RF_1LE0RA_0LA0RA_---0RG_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1RA1LF_1RE0LA_0RA0LA_---0LG_1LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2252_19 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LA1RF_1RE1LE_0LA1LE_---0RG_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1RA1LF_1LE1RE_0RA1RE_---0LG_1LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2252_20 : ~halts (TM_from_str "1RB1LD_0RC0LB_1RD---_1RE1LF_1LD0RA_1LG0LD_0RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RB_1LD---_1LE1RF_1RD0LA_1RG0RD_0LE1RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2252_21 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD0LC_0LE0RF_1LC1LE_---1RG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_1LD0RC_0RE0LF_1RC1RE_---1LG_1RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2252_22 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LD0RF_1LA0LC_---1RD_1RG0LF_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_1RD0LF_1RA0RC_---1LD_1LG0RF_0RG1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2252_23 : ~halts (TM_from_str "1RB1LD_0RC1RD_1LD0RE_1LA0LA_1RF---_0RC1LG_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LD_1RD0LE_1RA0RA_1LF---_0LC1RG_1LB1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2252_24 : ~halts (TM_from_str "1RB1LD_1LC0LE_0LC1RD_1LA0LA_0RC1RF_1LF0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RE_0RC1LD_1RA0RA_0LC1LF_1RF0LG_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
