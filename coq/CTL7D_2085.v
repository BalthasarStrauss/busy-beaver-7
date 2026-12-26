(* CTL7D_2085.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2085) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2085_00 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD1RA_1LB0LE_0LD0RF_1LE---_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1RD1LA_1RB0RE_0RD0LF_1RE---_0LD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2085_01 : ~halts (TM_from_str "1RB1RC_1RC1LB_0RD1LE_1LA1RF_---0LB_0RE1RG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RB_0LD1RE_1RA1LF_---0RB_0LE1LG_1LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2085_02 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RF_1RE0LE_1LB0LD_1RA1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD0LF_1LE0RE_1RB0RD_1LA1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2085_03 : ~halts (TM_from_str "1RB1RC_1RC1RD_0RD0LF_1LE0RE_1LA0LB_0LG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LD_0LD0RF_1RE0LE_1RA0RB_0RG0RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2085_04 : ~halts (TM_from_str "1RB1RD_0LC0LG_1LD1LC_0RE1LB_---1RF_0RA1RF_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0RG_1RD1RC_0LE1RB_---1LF_0LA1LF_0RC1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2085_05 : ~halts (TM_from_str "1RB1RD_0RC---_0RD0LG_1LE1RG_1LF0LC_0LA0RE_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_0LD0RG_1RE1LG_1RF0RC_0RA0LE_1LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2085_06 : ~halts (TM_from_str "1RB1RD_0RC0RA_1RD1LC_1RE1LF_1LC1LB_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LA_1LD1RC_1LE1RF_1RC1RB_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2085_07 : ~halts (TM_from_str "1RB1RD_0RC1LG_1LD0RA_1LE0LC_1LF0LB_1RA0LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RG_1RD0LA_1RE0RC_1RF0RB_1LA0RC_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2085_08 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD0RA_0LE---_1LG1LF_0LE0LC_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LB_1RD0LA_0RE---_1RG1RF_0RE0RC_1RA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2085_09 : ~halts (TM_from_str "1RB1RD_1LC0LB_0RA1LA_1LE1RC_1RF0LD_1RG0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RB_0LA1RA_1RE1LC_1LF0RD_1LG0LE_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2085_10 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA0LB_0RE1RG_0RC0RE_0LB0RC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA0RB_0LE1LG_0LC0LE_0RB0LC_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2085_11 : ~halts (TM_from_str "1RB1RD_1LC0LG_0LD1LB_1RE1RF_1RF---_1RA0RA_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RG_0RD1RB_1LE1LF_1LF---_1LA0LA_1LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2085_12 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LE1LD_1RB1LC_1RF0LF_1RB1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0RE1RD_1LB1RC_1LF0RF_1LB1RG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2085_13 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LG1LA_0LE0RG_0RB1LF_1LG---_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1RG1RA_0RE0LG_0LB1RF_1RG---_1RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2085_14 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LD1LC_1RA0LB_1RF0RC_1RG0RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_1RD1RC_1LA0RB_1LF0LC_1LG0LD_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2085_15 : ~halts (TM_from_str "1RB1RD_1LC1LA_1RA0LB_1LD0RE_1RG0LF_0RC1LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_1LA0RB_1RD0LE_1LG0RF_0LC1RB_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2085_16 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RA0LC_---0LE_0RF1RE_1RG1RF_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_0LA0RC_---0RE_0LF1LE_1LG1LF_1LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2085_17 : ~halts (TM_from_str "1RB1RD_1LC1LE_---1RA_1LE1RG_1RC0LF_1RB1LF_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_---1LA_1RE1LG_1LC0RF_1LB1RF_0RG0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2085_18 : ~halts (TM_from_str "1RB1RD_1LC1LE_0RA0LB_1LB0RF_1RB1RD_0RG1RE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_0LA0RB_1RB0LF_1LB1LD_0LG1LE_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2085_19 : ~halts (TM_from_str "1RB1RD_1LC1LG_1RA0LB_1RE0LC_0LG1RF_1LG---_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RG_1LA0RB_1LE0RC_0RG1LF_1RG---_0RD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2085_20 : ~halts (TM_from_str "1RB1RD_1LC1LG_1RF0LD_0LE0LG_1LB0RE_0RA1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RG_1LF0RD_0RE0RG_1RB0LE_0LA1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2085_21 : ~halts (TM_from_str "1RB1RD_1LC1RB_0LD1RA_1LE0RB_1LF0RD_1LA0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_0RD1LA_1RE0LB_1RF0LD_1RA0RG_---0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2085_22 : ~halts (TM_from_str "1RB1RD_1LC1RG_0RD0LC_1LB1RE_1RD0RF_0LB1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_0LD0RC_1RB1LE_1LD0LF_0RB1LE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2085_23 : ~halts (TM_from_str "1RB1RD_1RC---_0LD1LC_1RF0LE_0LC1LE_1RG1RA_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RD1RC_1LF0RE_0RC1RE_1LG1LA_0LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2085_24 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0LF_1LE1RG_1RA1LC_0LA0LC_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1LD0RF_1RE1LG_1LA1RC_0RA0RC_0RG0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
