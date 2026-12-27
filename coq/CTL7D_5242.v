(* CTL7D_5242.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5242) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5242_00 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD1LA_1LC0LE_1LG0RB_0LG---_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD1RA_1RC0RE_1RG0LB_0RG---_1LD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5242_01 : ~halts (TM_from_str "1RB1LF_1RC0RG_1LD0LD_1RE1LC_1LD0LA_1LA1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1RD0RD_1LE1RC_1RD0RA_1RA1LE_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5242_02 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD1RB_1RE0LG_1LA0RC_1LE0LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD1LB_1LE0RG_1RA0LC_1RE0RA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5242_03 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LD1LA_1RG1RE_---0LC_1LA1LC_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_1RD1RA_1LG1LE_---0RC_1RA1RC_1RE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5242_04 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LD1LA_1RG1RE_---0LC_1RF1LC_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_1RD1RA_1LG1LE_---0RC_1LF1RC_1RE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5242_05 : ~halts (TM_from_str "1RB1LG_0LC0RD_---1LA_0RE1RF_1RF0LA_1RA0RC_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LD_---1RA_0LE1LF_1LF0RA_1LA0LC_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5242_06 : ~halts (TM_from_str "1RB1LG_0RC---_0RD0RF_1RE1RA_1LC0LE_1RD1LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_0LD0LF_1LE1LA_1RC0RE_1LD1RG_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5242_07 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD0LF_1RE0LB_1LC0RA_1LA0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_1LD0RF_1LE0RB_1RC0LA_1RA0RF_1LF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5242_08 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LD1LA_1RE1RF_1LF0RD_---0LC_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LD_1RD1RA_1LE1LF_1RF0LD_---0RC_0LF1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5242_09 : ~halts (TM_from_str "1RB1LG_1LC0LB_1RG1LD_0LE0LD_1RF1RC_0RG---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RB_1LG1RD_0RE0RD_1LF1LC_0LG---_1LA0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5242_10 : ~halts (TM_from_str "1RB1LG_1LC0LE_1RD1RC_1LB0RA_1RA1LF_0LA0LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_1LD1LC_1RB0LA_1LA1RF_0RA0RF_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5242_11 : ~halts (TM_from_str "1RB1LG_1LC1LE_1RA0LD_1LA0LD_---1RF_0RC0RB_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RE_1LA0RD_1RA0RD_---1LF_0LC0LB_1LC0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5242_12 : ~halts (TM_from_str "1RB1LG_1LC1RB_0RF0LD_1LE0RB_0LC0LA_1LA1RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_0LF0RD_1RE0LB_0RC0RA_1RA1LD_0RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5242_13 : ~halts (TM_from_str "1RB1LG_1RC0LB_1LD0RF_0LB1LE_0LA1LD_---0RA_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RB_1RD0LF_0RB1RE_0RA1RD_---0LA_1LF1LB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5242_14 : ~halts (TM_from_str "1RB1RA_0RC0RE_1RD0RA_1LE0RG_0LF0LD_1LA0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LE_1LD0LA_1RE0LG_0RF0RD_1RA0RD_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5242_15 : ~halts (TM_from_str "1RB1RA_1LC0LE_1RB1LD_1LE1LF_1RA1LG_1RD0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_1LB1RD_1RE1RF_1LA1RG_1LD0RC_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5242_16 : ~halts (TM_from_str "1RB1RA_1LC1RF_---0LD_0LE0LA_1RF0LG_1LF0RA_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_---0RD_0RE0RA_1LF0RG_1RF0LA_0LC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5242_17 : ~halts (TM_from_str "1RB1RC_1LA0RG_---1RD_1LE0RA_0LG0LF_1RE1LE_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LG_---1LD_1RE0LA_0RG0RF_1LE1RE_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5242_18 : ~halts (TM_from_str "1RB1RC_1LC0RC_0LB1RD_---1RE_1LF0RE_1LA0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LC_0RB1LD_---1LE_1RF0LE_1RA0RG_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5242_19 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA1LD_1LE0LD_0LF0LG_1RG1RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1LA1RD_1RE0RD_0RF0RG_1LG1LB_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5242_20 : ~halts (TM_from_str "1RB1RC_1LC1RE_1RF1LD_0RA0LE_1LD1LC_---0RG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_1LF1RD_0LA0RE_1RD1RC_---0LG_1RE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5242_21 : ~halts (TM_from_str "1RB1RD_0LC0RF_0RG0LD_1RE1LE_0LF0RC_1RA1LB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LF_0LG0RD_1LE1RE_0RF0LC_1LA1RB_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5242_22 : ~halts (TM_from_str "1RB1RD_0RC0RA_0RD---_1LD0LE_1LA0LF_1RB0LG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LA_0LD---_1RD0RE_1RA0RF_1LB0RG_1LD0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5242_23 : ~halts (TM_from_str "1RB1RD_1LC---_1RD0RA_1LE1RC_0LF1LF_0RG0LE_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1LD0LA_1RE1LC_0RF1RF_0LG0RE_1LD1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5242_24 : ~halts (TM_from_str "1RB1RD_1LC---_1RD0RA_1LE1RC_0LG1LF_1LE0LE_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1LD0LA_1RE1LC_0RG1RF_1RE0RE_0LC0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
