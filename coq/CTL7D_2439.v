(* CTL7D_2439.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2439) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2439_00 : ~halts (TM_from_str "1RB0RC_0RC0LD_1RD0LD_1RE1LG_1LF0LA_0LB1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RD_1LD0RD_1LE1RG_1RF0RA_0RB1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2439_01 : ~halts (TM_from_str "1RB0RC_0RC1LE_1LD1RA_1LB1LG_1LD1LF_0LD0LB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RE_1RD1LA_1RB1RG_1RD1RF_0RD0RB_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2439_02 : ~halts (TM_from_str "1RB0RC_0RC1LF_1RD0LD_1RE1LG_1LB0LA_1RD0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RF_1LD0RD_1LE1RG_1RB0RA_1LD0LC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2439_03 : ~halts (TM_from_str "1RB0RC_1LC---_1RE1LD_1RA0LE_1LF0RD_0LG1LE_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1LE1RD_1LA0RE_1RF0LD_0RG1RE_0RA0RD") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2439_04 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RA0LB_1LE0RB_0RD0LF_1LG1LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LA0RB_1RE0LB_0LD0RF_1RG1RB_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2439_05 : ~halts (TM_from_str "1RB0RC_1LC0LD_1RE1LD_0RD0LC_1RA1RF_0RG---_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RD_1LE1RD_0LD0RC_1LA1LF_0LG---_1RF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2439_06 : ~halts (TM_from_str "1RB0RC_1LC0RF_1RA0LD_1LC0LE_1LD0RA_1RG---_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1LA0RD_1RC0RE_1RD0LA_1LG---_0LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2439_07 : ~halts (TM_from_str "1RB0RC_1LC0RG_1LD0LC_1LE0LC_0RF1RE_0RA1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1RD0RC_1RE0RC_0LF1LE_0LA1LA_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2439_08 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RF0LD_1LE0LA_0LC1LE_0RA0RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1LF0RD_1RE0RA_0RC1RE_0LA0LE_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2439_09 : ~halts (TM_from_str "1RB0RC_1LC1RB_1LD0LC_1RE1LA_0LG0RF_1RG---_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_1RD0RC_1LE1RA_0RG0LF_1LG---_0LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2439_10 : ~halts (TM_from_str "1RB0RC_1LC1RD_1LA1LC_1LB1RE_1RG1LF_1RE0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_1RA1RC_1RB1LE_1LG1RF_1LE0RF_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2439_11 : ~halts (TM_from_str "1RB0RC_1LC1RE_0LD0LD_0LE0LC_1RF1RG_0RA0RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_0RD0RD_0RE0RC_1LF1LG_0LA0LF_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2439_12 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RE0LD_0LE1LF_1RA0RD_0LC0RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1LE0RD_0RE1RF_1LA0LD_0RC0LC_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2439_13 : ~halts (TM_from_str "1RB0RC_1RC0LA_0LD0RE_0LE1LD_1RB1LF_1RC1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RA_0RD0LE_0RE1RD_1LB1RF_1LC1RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2439_14 : ~halts (TM_from_str "1RB0RC_1RC0RG_1LD0RF_---0LE_1LF0LE_0LG1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LG_1RD0LF_---0RE_1RF0RE_0RG1RF_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2439_15 : ~halts (TM_from_str "1RB0RC_1RC1RA_1LD0LB_1RG0RE_0RA1LF_0LE1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LA_1RD0RB_1LG0LE_0LA1RF_0RE1RF_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2439_16 : ~halts (TM_from_str "1RB0RD_0LC1LC_0LD1LC_1RE0LE_1RF1LG_1RB0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RC_0RD1RC_1LE0RE_1LF1RG_1LB0RA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2439_17 : ~halts (TM_from_str "1RB0RD_0LC1LD_1RE1LA_1LC1LB_0RF0LD_1RG1RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RD_1LE1RA_1RC1RB_0LF0RD_1LG1LC_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2439_18 : ~halts (TM_from_str "1RB0RD_0LC1LE_1RD1LB_1RA---_0LB1RF_1RG0RE_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RE_1LD1RB_1LA---_0RB1LF_1LG0LE_0RF1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2439_19 : ~halts (TM_from_str "1RB0RD_0RC0RF_1LD0RC_0LE0LC_1RA1LA_1RA1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LF_1RD0LC_0RE0RC_1LA1RA_1LA1LG_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2439_20 : ~halts (TM_from_str "1RB0RD_0RC0RG_1RD0LD_1RE1RA_1LF0LC_1RD1LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LG_1LD0RD_1LE1LA_1RF0RC_1LD1RE_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2439_21 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LD1RA_1RE0RF_0RB1LG_1RE0LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RB_1RD1LA_1LE0LF_0LB1RG_1LE0RE_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2439_22 : ~halts (TM_from_str "1RB0RD_1LC0LD_0RA0LD_1LE1RF_0LC0LB_0RG---_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RD_0LA0RD_1RE1LF_0RC0RB_0LG---_0LC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2439_23 : ~halts (TM_from_str "1RB0RD_1LC0RC_0LD0LC_1RE1LF_0RA1LA_1LB1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_0RD0RC_1LE1RF_0LA1RA_1RB1RG_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2439_24 : ~halts (TM_from_str "1RB0RD_1LC0RC_1LG1LD_1RE0LC_0RF0RA_0LC---_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_1RG1RD_1LE0RC_0LF0LA_0RC---_1RD1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
