(* CTL7D_2476.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2476) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2476_00 : ~halts (TM_from_str "1RB1LB_0RC0LF_1RD0LA_1RE1LG_1LF0RA_---1LG_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RF_1LD0RA_1LE1RG_1RF0LA_---1RG_0RC0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2476_01 : ~halts (TM_from_str "1RB1LB_0RC1LF_1RD0LA_1LE0RG_---1RA_0LB0LF_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RF_1LD0RA_1RE0LG_---1LA_0RB0RF_1LC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2476_02 : ~halts (TM_from_str "1RB1LB_1LA0RC_1LG0RD_0LF1LE_0LF---_0RA0LG_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0LC_1RG0LD_0RF1RE_0RF---_0LA0RG_1RF0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2476_03 : ~halts (TM_from_str "1RB1LB_1LA0RC_1RE1LD_0LD1LA_0LA0RF_1RG0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0LC_1LE1RD_0RD1RA_0RA0LF_1LG0RG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2476_04 : ~halts (TM_from_str "1RB1LB_1LA1RC_0LD0LC_1RD0RE_1RF0LB_0RG0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA1LC_0RD0RC_1LD0LE_1LF0RB_0LG0LE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2476_05 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LD1LD_0RA0LC_0RC0RF_0RG0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_0RD1RD_0LA0RC_0LC0LF_0LG0RD_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2476_06 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD1LD_1RE0LD_1RF0RD_1LB0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_0LD1RD_1LE0RD_1LF0LD_1RB0LG_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2476_07 : ~halts (TM_from_str "1RB1LB_1RC0LC_1LD0RB_---1RE_1LF1LE_0RG0LA_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RC_1RD0LB_---1LE_1RF1RE_0LG0RA_0RA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2476_08 : ~halts (TM_from_str "1RB1LB_1RC0RA_1LD0RE_0LA0LC_1LC1RF_0RG0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LA_1RD0LE_0RA0RC_1RC1LF_0LG0LA_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2476_09 : ~halts (TM_from_str "1RB1LB_1RC1RE_1RD0RA_0RE---_0LF0LG_1LA0RB_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LE_1LD0LA_0LE---_0RF0RG_1RA0LB_1RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2476_10 : ~halts (TM_from_str "1RB1LC_0LA---_0LD0LC_0RE0LA_1RF0LA_0RG1RD_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA---_0RD0RC_0LE0RA_1LF0RA_0LG1LD_1LA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2476_11 : ~halts (TM_from_str "1RB1LC_0LA0RF_1RC1LD_1LA0LE_0RA1LA_1RD1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LF_1LC1RD_1RA0RE_0LA1RA_1LD1LG_---0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2476_12 : ~halts (TM_from_str "1RB1LC_0LA1LD_1LA1LG_---1LE_0RF1RC_0RA1RF_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RD_1RA1RG_---1RE_0LF1LC_0LA1LF_1LB0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2476_13 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RF1RE_0RB1LB_---0RG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LF1LE_0LB1RB_---0LG_1RG1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2476_14 : ~halts (TM_from_str "1RB1LC_0LA1RD_1RB1LF_0RE0RG_1RA0RF_1LC0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1LB1RF_0LE0LG_1LA0LF_1RC0RA_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2476_15 : ~halts (TM_from_str "1RB1LC_0LC0RC_1LD1LC_0LE0LB_0RF0LE_1RG---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LC_1RD1RC_0RE0RB_0LF0RE_1LG---_1LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2476_16 : ~halts (TM_from_str "1RB1LC_0LC0RD_0LA1LA_1RE1RC_0LD1RF_0RG0RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_0RA1RA_1LE1LC_0RD1LF_0LG0LE_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2476_17 : ~halts (TM_from_str "1RB1LC_0LC0RE_0LG1LD_0RB---_1RF0RA_1LA1LC_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LE_0RG1RD_0LB---_1LF0LA_1RA1RC_1LC1RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2476_18 : ~halts (TM_from_str "1RB1LC_0LC1LB_1RD1LA_0RE0LB_---0RF_1RG1RF_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RB_1LD1RA_0LE0RB_---0LF_1LG1LF_0RC1LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2476_19 : ~halts (TM_from_str "1RB1LC_0RC0LC_1LD0LE_1LE1RD_1RF1LA_0RB0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RC_1RD0RE_1RE1LD_1LF1RA_0LB0LG_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2476_20 : ~halts (TM_from_str "1RB1LC_0RC0LG_1LD0RD_0LA1RE_0RF0RB_1RG0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RG_1RD0LD_0RA1LE_0LF0LB_1LG0RC_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2476_21 : ~halts (TM_from_str "1RB1LC_0RC0RF_1LD1RB_1LE0RE_1LA0LD_0RG0RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LF_1RD1LB_1RE0LE_1RA0RD_0LG0LC_---1RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2476_22 : ~halts (TM_from_str "1RB1LC_0RC1RD_1LD0LA_1RE0LG_---0RF_1LC1RA_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LD_1RD0RA_1LE0RG_---0LF_1RC1LA_1RF1RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2476_23 : ~halts (TM_from_str "1RB1LC_1LA0RA_1RD---_0LG0RE_0RF0LF_1LD1RD_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LA_1LD---_0RG0LE_0LF0RF_1RD1LD_1RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2476_24 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LA_0RF1RB_1LC1RD_---0RG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RA_0LF1LB_1RC1LD_---0LG_0RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
