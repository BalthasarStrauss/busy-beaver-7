(* CTL7D_3466.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3466) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3466_00 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LB0LF_1RE0RA_1RB0RA_0LG---_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1RB0RF_1LE0LA_1LB0LA_0RG---_0RE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3466_01 : ~halts (TM_from_str "1RB0LC_1LA1LF_1RD0LD_0RE0LG_1LA0RF_0LC1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RF_1LD0RD_0LE0RG_1RA0LF_0RC1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3466_02 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LF_1RD1RE_0RA1RG_1LC1LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA0RF_1LD1LE_0LA1LG_1RC1RC_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3466_03 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB0RF_0RE1LD_1RC0LB_1RE0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RB0LF_0LE1RD_1LC0RB_1LE0LG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3466_04 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD0LF_0RE0RC_1LB1RF_1RD0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_1LD0RF_0LE0LC_1RB1LF_1LD0RB_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3466_05 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA1LB_1RF1RE_0RC1LA_---1RG_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA1RB_1LF1LE_0LC1RA_---1LG_0RB0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3466_06 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LE0RD_---0RB_1LA1LB_1RC1LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RE0LD_---0LB_1RA1RB_1LC1RG_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3466_07 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RB1LD_1LE1LA_1RC1LE_0RG0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1LB1RD_1RE1RA_1LC1RE_0LG0RE_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3466_08 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RB1LD_1RE1LA_1RC1LE_0RG0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1LB1RD_1LE1RA_1LC1RE_0LG0RE_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3466_09 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LA1LD_0RE1LC_---1RF_1LF1LA_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1RA1RD_0LE1RC_---1LF_1RF1RA_0LF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3466_10 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RF1LD_1LA0LE_---1RD_1LG0RB_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1LF1RD_1RA0RE_---1LD_1RG0LB_0LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3466_11 : ~halts (TM_from_str "1RB0LC_1LC1RE_0RE0LD_1LE1LF_1RB1RF_0LG0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0LE0RD_1RE1RF_1LB1LF_0RG0RA_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3466_12 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LG1LD_1RE0LA_1LA0RF_1LA1RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_0RG1RD_1LE0RA_1RA0LF_1RA1LE_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3466_13 : ~halts (TM_from_str "1RB0LC_1LC1RG_1LE1RD_0RF0RB_0RE0LF_1LA1RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_1RE1LD_0LF0LB_0LE0RF_1RA1LE_0LA---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3466_14 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0LD_1RE0LC_1RF0RD_1LG0RG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD0RD_1LE0RC_1LF0LD_1RG0LG_0LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3466_15 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD1LF_1LA1LE_1LG0RA_---1RE_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LB_1RD1RF_1RA1RE_1RG0LA_---1LE_0RE1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3466_16 : ~halts (TM_from_str "1RB0LC_1RC0RE_0RD1LF_1LA1RD_1LB1LE_1LG0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_0LD1RF_1RA1LD_1RB1RE_1RG0RB_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3466_17 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD---_0LG1RB_0RF0RA_1LC1LA_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD---_0RG1LB_0LF0LA_1RC1RA_1RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3466_18 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD0LE_0LG1LC_1LF0RA_0LA0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD0RE_0RG1RC_1RF0LA_0RA0RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3466_19 : ~halts (TM_from_str "1RB0LC_1RC0RG_0RD0LA_1LE1RF_1LC0LD_0RA0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_0LD0RA_1RE1LF_1RC0RD_0LA0LE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3466_20 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD0RC_1LA0LE_1LC1LF_0RA---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD0LC_1RA0RE_1RC1RF_0LA---_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3466_21 : ~halts (TM_from_str "1RB0LC_1RC1LA_1LD0LG_1RE1LD_1LF0RD_1LA1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RA_1RD0RG_1LE1RD_1RF0LD_1RA1RF_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3466_22 : ~halts (TM_from_str "1RB0LC_1RC1RD_0LD1LC_0RE0LC_1LF---_1RF0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LD_0RD1RC_0LE0RC_1RF---_1LF0LG_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3466_23 : ~halts (TM_from_str "1RB0LD_0LC0RE_---0RD_1LA0LF_0RF1LE_1LG1LA_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LE_---0LD_1RA0RF_0LF1RE_1RG1RA_1RD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3466_24 : ~halts (TM_from_str "1RB0LD_0LC1RD_1LA1LC_1LF0RE_1RF0RC_1RC1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LD_1RA1RC_1RF0LE_1LF0LC_1LC1RG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
