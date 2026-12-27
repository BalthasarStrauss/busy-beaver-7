(* CTL7D_3023.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3023) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3023_00 : ~halts (TM_from_str "1RB1RC_1LC1LF_1RG1LD_1LE0LB_1LF0LE_1RF0RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RF_1LG1RD_1RE0RB_1RF0RE_1LF0LB_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3023_01 : ~halts (TM_from_str "1RB1RC_1LC1LG_1RD1RA_1RE0RC_1RF---_0LB1LF_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RG_1LD1LA_1LE0LC_1LF---_0RB1RF_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3023_02 : ~halts (TM_from_str "1RB1RC_1LC1RE_---1LD_1LA0LD_1LF1RF_1RG1LB_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_---1RD_1RA0RD_1RF1LF_1LG1RB_0LA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3023_03 : ~halts (TM_from_str "1RB1RC_1LC1RE_0RB1LD_0LC0LA_0RF1RC_1RG0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_0LB1RD_0RC0RA_0LF1LC_1LG0RD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3023_04 : ~halts (TM_from_str "1RB1RC_1LC1RE_1LD0LB_1RA1LC_0LF1RG_0LB0RD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1RD0RB_1LA1RC_0RF1LG_0RB0LD_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3023_05 : ~halts (TM_from_str "1RB1RC_1LC1RE_1LD1RC_1RA1LB_0RG1LF_0LA0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1RD1LC_1LA1RB_0LG1RF_0RA0RD_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3023_06 : ~halts (TM_from_str "1RB1RC_1LC1RG_1LE0LD_1LC0RG_1LF1LC_1LG---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_1RE0RD_1RC0LG_1RF1RC_1RG---_1LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3023_07 : ~halts (TM_from_str "1RB1RC_1RC---_1RD0RD_1RE1RA_1LF0LG_1LB1LE_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1LD0LD_1LE1LA_1RF0RG_1RB1RE_1LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3023_08 : ~halts (TM_from_str "1RB1RC_1RC0LB_1LD1RC_1LG1LE_1RG1LF_1RB0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RB_1RD1LC_1RG1RE_1LG1RF_1LB0RD_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3023_09 : ~halts (TM_from_str "1RB1RC_1RC0LG_1RD0LE_1LC0RF_1RA0LC_1RG---_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RG_1LD0RE_1RC0LF_1LA0RC_1LG---_1LE0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3023_10 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD0RF_1RE0LE_1RB0LD_1RA1RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1RD0LF_1LE0RE_1LB0RD_1LA1LA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3023_11 : ~halts (TM_from_str "1RB1RC_1RC1LE_1RD0RA_1LB0LA_0RF0LF_---1LG_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RE_1LD0LA_1RB0RA_0LF0RF_---1RG_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3023_12 : ~halts (TM_from_str "1RB1RD_0LC0LG_1LD1LC_0RE1RF_0RA1RE_---1LG_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0RG_1RD1RC_0LE1LF_0LA1LE_---1RG_0LA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3023_13 : ~halts (TM_from_str "1RB1RD_0LC0RF_0LD0RC_1LE---_1RA0LE_1RG0LG_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LF_0RD0LC_1RE---_1LA0RE_1LG0RG_0LA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3023_14 : ~halts (TM_from_str "1RB1RD_0RC0LA_0RD---_1RE0RE_0LF1LF_1RG1LE_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RA_0LD---_1LE0LE_0RF1RF_1LG1RE_0LA0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3023_15 : ~halts (TM_from_str "1RB1RD_0RC0LE_0RD0LA_1LD1LB_1LC0LF_---1LG_1LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RE_0LD0RA_1RD1RB_1RC0RF_---1RG_1RB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3023_16 : ~halts (TM_from_str "1RB1RD_0RC0LF_1RD0RA_1LE0RC_1LB1LD_0LG---_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RF_1LD0LA_1RE0LC_1RB1RD_0RG---_0RE1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3023_17 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LD1LC_1RE0LG_1RF0RD_---1RG_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0RD1RC_1LE0RG_1LF0LD_---1LG_1RD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3023_18 : ~halts (TM_from_str "1RB1RD_1LC0RG_---1RA_1LE0LC_1RD1LF_0LA0LE_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_---1LA_1RE0RC_1LD1RF_0RA0RE_1LC1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3023_19 : ~halts (TM_from_str "1RB1RD_1LC0RG_---1RA_1LE1RB_1RD1LF_0LA0LE_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_---1LA_1RE1LB_1LD1RF_0RA0RE_1LC1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3023_20 : ~halts (TM_from_str "1RB1RD_1LC1LA_1RA0LB_0LE0RG_---1LF_1LB1RF_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_1LA0RB_0RE0LG_---1RF_1RB1LF_0LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3023_21 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RA0LC_---0RE_0LB1RF_1RG1RE_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_0LA0RC_---0LE_0RB1LF_1LG1LE_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3023_22 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LF1LD_0RE0LC_---0LB_1RG0RF_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_1RF1RD_0LE0RC_---0RB_1LG0LF_0LA1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3023_23 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LA1LD_1LE0RG_1LB---_1LG0RD_0LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_1RA1RD_1RE0LG_1RB---_1RG0LD_0RF0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3023_24 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LD1LC_1RE0LF_0RA1RE_---1LG_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_1RD1RC_1LE0RF_0LA1LE_---1RG_0RC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
