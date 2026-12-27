(* CTL7D_4131.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4131) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4131_00 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LD1LC_1RA0LD_1RG1RA_0RA0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LF_1RD1RC_1LA0RD_1LG1LA_0LA0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4131_01 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1RC_1LA1LE_1LF1RE_0LA0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RA_1RD1LC_1RA1RE_1RF1LE_0RA0RG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4131_02 : ~halts (TM_from_str "1RB0RE_0RC1RA_1LD1RC_0LE1RG_1RF0LD_0RB---_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LA_1RD1LC_0RE1LG_1LF0RD_0LB---_1RE0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4131_03 : ~halts (TM_from_str "1RB0RE_0RC1RB_1LD1LF_1RE0RF_0RG0LC_1RA1LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LB_1RD1RF_1LE0LF_0LG0RC_1LA1RC_---1LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4131_04 : ~halts (TM_from_str "1RB0RE_1LB0LC_0RD0LG_1RA---_1RF1RC_1RA0LF_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB0RC_0LD0RG_1LA---_1LF1LC_1LA0RF_1RF1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4131_05 : ~halts (TM_from_str "1RB0RE_1LB0RC_1RE0LD_1LC1LF_1LG1RA_1LD1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB0LC_1LE0RD_1RC1RF_1RG1LA_1RD1RD_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4131_06 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RA0LD_1LB1LG_0RF1RB_1RA1LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1LA0RD_1RB1RG_0LF1LB_1LA1RF_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4131_07 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RF1LD_0LE1LC_0RA1LF_1RA1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1LF1RD_0RE1RC_0LA1RF_1LA1RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4131_08 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA0LD_0LC0LB_0LE0RF_1RG---_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_1LA0RD_0RC0RB_0RE0LF_1LG---_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4131_09 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RD1LD_1RA0LF_0RB1RF_1RG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1LD1RD_1LA0RF_0LB1LF_1LG0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4131_10 : ~halts (TM_from_str "1RB0RE_1LC0RE_1RE0LD_0LC1LD_1RA0LF_1LE1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LE_1LE0RD_0RC1RD_1LA0RF_1RE1RG_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4131_11 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LD1RC_1LF1LE_1LB1LF_1LA0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1RD1LC_1RF1RE_1RB1RF_1RA0RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4131_12 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1LG_0RF0LE_1RA0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1RG_0LF0RE_1LA0LE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4131_13 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1LG_0RF1RA_1RA0RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_0RB1RG_0LF1LA_1LA0LC_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4131_14 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_1LC0LF_1RA1LE_1LG1LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA0RD_1RC0RF_1LA1RE_1RG1RC_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4131_15 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RF0LD_1LE0LF_1RA1LE_1LG1LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LF0RD_1RE0RF_1LA1RE_1RG1RC_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4131_16 : ~halts (TM_from_str "1RB0RE_1LC1LD_1LA0RC_---0LE_1RF0LF_0RG1LD_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_1RA0LC_---0RE_1LF0RF_0LG1RD_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4131_17 : ~halts (TM_from_str "1RB0RE_1LC1LE_---0LD_1RD1LE_1LF1RA_0LG0LF_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RE_---0RD_1LD1RE_1RF1LA_0RG0RF_0LD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4131_18 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RB1LD_0LB0LC_0RF0LG_1LC0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0LB1RD_0RB0RC_0LF0RG_1RC0RD_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4131_19 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD1LC_0RB0LF_1RG1RB_0LC1RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD1RC_0LB0RF_1LG1LB_0RC1LC_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4131_20 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LF1LD_1LA0LG_1LG0LF_0RA---_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RF1RD_1RA0RG_1RG0RF_0LA---_1RD1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4131_21 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LD0RD_1RF0LE_0LC1LA_0RA0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1RD0LD_1LF0RE_0RC1RA_0LA0LG_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4131_22 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LD1RE_---0LE_1RG1LF_1LA0LB_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1RD1LE_---0RE_1LG1RF_1RA0RB_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4131_23 : ~halts (TM_from_str "1RB0RE_1RC0RB_1LD0RA_0LE0LC_1LA0LF_1LG---_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LB_1RD0LA_0RE0RC_1RA0RF_1RG---_0RC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4131_24 : ~halts (TM_from_str "1RB0RE_1RC0RD_1LB1LE_---0LE_1LF0RG_1LC0RC_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LD_1RB1RE_---0RE_1RF0LG_1RC0LC_1RC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
