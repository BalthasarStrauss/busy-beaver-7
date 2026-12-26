(* CTL7D_1561.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1561) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1561_00 : ~halts (TM_from_str "1RB1RD_1LC0RC_1RE1LD_0LC1LC_0RF1RA_---1RG_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LC_1LE1RD_0RC1RC_0LF1LA_---1LG_0LF0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1561_01 : ~halts (TM_from_str "1RB1RD_1LC0RC_1RE1LD_1RB0LG_1RF0LA_1RD---_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LC_1LE1RD_1LB0RG_1LF0RA_1LD---_0RE0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1561_02 : ~halts (TM_from_str "1RB1RD_1LC0RC_1RF0RD_1LA0LE_1LD0LG_1RA---_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LC_1LF0LD_1RA0RE_1RD0RG_1LA---_0RD0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1561_03 : ~halts (TM_from_str "1RB1RD_1LC0RC_1RF1RA_1RE0LC_0RB1LG_---1LE_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LC_1LF1LA_1LE0RC_0LB1RG_---1RE_0RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1561_04 : ~halts (TM_from_str "1RB1RD_1LC0RC_1RF1RA_1RE1RB_0RB1LG_---1LE_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LC_1LF1LA_1LE1LB_0LB1RG_---1RE_0RA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1561_05 : ~halts (TM_from_str "1RB1RD_1LC0RC_1RG1RA_0LE0LC_0RB1LF_0LA0LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LC_1LG1LA_0RE0RC_0LB1RF_0RA0RE_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1561_06 : ~halts (TM_from_str "1RB1RD_1LC0RC_1RG1RA_0LE1RB_0RB1LF_0LA0LE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LC_1LG1LA_0RE1LB_0LB1RF_0RA0RE_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1561_07 : ~halts (TM_from_str "1RB1RD_1LC0RC_1RG1RA_1LE1LF_0RB1LA_0LE0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LC_1LG1LA_1RE1RF_0LB1RA_0RE0RD_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1561_08 : ~halts (TM_from_str "1RB1RD_1LC0RC_1RG1RA_1LE1RB_1RF1LF_0LA0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LC_1LG1LA_1RE1LB_1LF1RF_0RA0RE_---0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1561_09 : ~halts (TM_from_str "1RB1RD_1LC0RD_---1RD_1LG0LE_1LF1LE_0LD0LB_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_---1LD_1RG0RE_1RF1RE_0RD0RB_0LA1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1561_10 : ~halts (TM_from_str "1RB1RD_1LC0RD_0RA0LD_1RE0LE_1LB1RF_1RG0RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_0LA0RD_1LE0RE_1RB1LF_1LG0LB_0LC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1561_11 : ~halts (TM_from_str "1RB1RD_1LC0RD_1LF0LD_1LE1RG_0RA0LB_1LG---_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_1RF0RD_1RE1LG_0LA0RB_1RG---_1LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1561_12 : ~halts (TM_from_str "1RB1RD_1LC0RD_1LF0LD_1LE1RG_0RA0LB_1RD---_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_1RF0RD_1RE1LG_0LA0RB_1LD---_1LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1561_13 : ~halts (TM_from_str "1RB1RD_1LC0RD_1RA1LC_1RA0LE_1RA0LF_0LG1LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LD_1LA1RC_1LA0RE_1LA0RF_0RG1RD_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1561_14 : ~halts (TM_from_str "1RB1RD_1LC0RE_---0LD_1RE0LF_1RA1LG_1LA1RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_---0RD_1LE0RF_1LA1RG_1RA1LB_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1561_15 : ~halts (TM_from_str "1RB1RD_1LC0RE_---0RD_0LE1LD_1RF0LF_1RG1LC_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_---0LD_0RE1RD_1LF0RF_1LG1RC_1RA0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1561_16 : ~halts (TM_from_str "1RB1RD_1LC0RE_---1LD_1LA1RF_1LC1LF_0RA0LG_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_---1RD_1RA1LF_1RC1RF_0LA0RG_0RC1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1561_17 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LA0LD_1LE0LG_1RB1RF_0RB0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0RA0RD_1RE0RG_1LB1LF_0LB0RF_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1561_18 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LA0LD_1LE0LG_1RB1RF_0RB0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0RA0RD_1RE0RG_1LB1LF_0LB0RF_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1561_19 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LA0LD_1LE1LG_1RB1RF_0RB0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0RA0RD_1RE1RG_1LB1LF_0LB0RF_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1561_20 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LA0LD_1RE0LF_0RC1RA_1LG1LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0RA0RD_1LE0RF_0LC1LA_1RG1RB_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1561_21 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LA0LD_1RE0LF_1RA1LG_1LA0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0RA0RD_1LE0RF_1LA1RG_1RA0LC_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1561_22 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LC0LD_1RE0LF_1RA0LG_1LA1RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0RC0RD_1LE0RF_1LA0RG_1RA1LB_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1561_23 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LD0LD_1RE0LF_1RA1LG_1LA0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0RD0RD_1LE0RF_1LA1RG_1RA0LB_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1561_24 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RA0LD_0LB0LF_1RA0LF_1LE0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0LA0RD_0RB0RF_1LA0RF_1RE0RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
