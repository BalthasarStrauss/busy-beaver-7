(* CTL7D_1481.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1481) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1481_00 : ~halts (TM_from_str "1RB1RC_1LC0RD_0RD1LB_0RA0LE_1LF---_1RB0LG_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LD_0LD1RB_0LA0RE_1RF---_1LB0RG_0RD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1481_01 : ~halts (TM_from_str "1RB1RC_1LC0RD_0RE0LD_1RA0LC_0LA1RF_1RG---_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LD_0LE0RD_1LA0RC_0RA1LF_1LG---_0LA0RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1481_02 : ~halts (TM_from_str "1RB1RC_1LC0RE_0RA1RD_0RC1LE_1RF0LE_0LG0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_0LA1LD_0LC1RE_1LF0RE_0RG0LG_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1481_03 : ~halts (TM_from_str "1RB1RC_1LC0RE_0RF0LD_1RE1LD_0LB0LE_---1RG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_0LF0RD_1LE1RD_0RB0RE_---1LG_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1481_04 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LA1LD_1LC0LC_1RB0RF_1RG0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1RA1RD_1RC0RC_1LB0LF_1LG0RC_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1481_05 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RG_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1RD0RB_1LA1RC_1LA0LF_---1LG_1LG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1481_06 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_1LA1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1RD0RB_1LA1RC_1LA0LF_1RA1LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1481_07 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA1RF_---0RG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1RD0RB_1LA1RC_1LA1LF_---0LG_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1481_08 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LD0LB_1RB1LG_1LB0RF_1RB1LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1RD0RB_1LB1RG_1RB0LF_1LB1RF_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1481_09 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LD1RA_1RC1LB_0RG1LF_0LD---_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1RD1LA_1LC1RB_0LG1RF_0RD---_---0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1481_10 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LD1RA_1RC1LB_0RG1LF_1RE0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1RD1LA_1LC1RB_0LG1RF_1LE0RD_---0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1481_11 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LF0LD_1LA0LA_1RF0RG_0LF0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1RF0RD_1RA0RA_1LF0LG_0RF0LA_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1481_12 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LF0LD_1LA1LE_0LF1RA_1RA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1RF0RD_1RA1RE_0RF1LA_1LA0RG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1481_13 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LF0LD_1LE1LG_1RB0RA_1LE1LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1RF0RD_1RE1RG_1LB0LA_1RE1RB_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1481_14 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RB1LD_1LA1LF_1RB1LE_---0LG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1LB1RD_1RA1RF_1LB1RE_---0RG_1RE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1481_15 : ~halts (TM_from_str "1RB1RC_1LC0RF_0LD1LB_1LE0RA_1RE1RD_0RG0LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_0RD1RB_1RE0LA_1LE1LD_0LG0RB_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1481_16 : ~halts (TM_from_str "1RB1RC_1LC0RF_0LE0LD_0LB0LA_1RA0RD_0LF1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_0RE0RD_0RB0RA_1LA0LD_0RF1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1481_17 : ~halts (TM_from_str "1RB1RC_1LC0RF_0RA0LD_1LE0LB_0LB1LD_0LD0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_0LA0RD_1RE0RB_0RB1RD_0RD0LG_---0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1481_18 : ~halts (TM_from_str "1RB1RC_1LC0RF_0RA0LD_1LE0LB_1RE1LD_0LD0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_0LA0RD_1RE0RB_1LE1RD_0RD0LG_---0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1481_19 : ~halts (TM_from_str "1RB1RC_1LC0RF_0RA0LD_1LE0LF_1LA0LE_1RC0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_0LA0RD_1RE0RF_1RA0RE_1LC0LG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1481_20 : ~halts (TM_from_str "1RB1RC_1LC0RF_0RD0LD_1LE0LC_1LA1LE_0RG0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_0LD0RD_1RE0RC_1RA1RE_0LG0LE_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1481_21 : ~halts (TM_from_str "1RB1RC_1LC0RF_0RE0LD_1LC1LG_---1RA_1RB0LG_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_0LE0RD_1RC1RG_---1LA_1LB0RG_1RF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1481_22 : ~halts (TM_from_str "1RB1RC_1LC0RF_0RE1LD_0LB1LA_1RG0RA_0LD1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_0LE1RD_0RB1RA_1LG0LA_0RD1LA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1481_23 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LA0LD_1LE1LC_1RB0LB_0RE0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RA0RD_1RE1RC_1LB0RB_0LE0LG_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1481_24 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD0LB_1LE1LC_1LF1RG_1RA0RD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD0RB_1RE1RC_1RF1LG_1LA0LD_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
