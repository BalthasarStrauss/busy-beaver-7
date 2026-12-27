(* CTL7D_4614.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4614) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4614_00 : ~halts (TM_from_str "1RB1LD_0RC1RE_1RD1RG_1LA0LA_1RF1RB_1RG---_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1LD1LG_1RA0RA_1LF1LB_1LG---_0RD0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4614_01 : ~halts (TM_from_str "1RB1LD_1RC0RD_0LD---_1RF0LE_1LA1LE_1RG1LF_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_0RD---_1LF0RE_1RA1RE_1LG1RF_0RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4614_02 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RD_0LG0LE_1LC1LA_1LE1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LD_0RG0RE_1RC1RA_1RE1LF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4614_03 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD---_0LA0LE_0LG1LA_1LE1RF_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1LD---_0RA0RE_0RG1RA_1RE1LF_1LF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4614_04 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1RC_1LE0LA_0RE1RF_0RE0RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1LC_1RE0RA_0LE1LF_0LE0LC_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4614_05 : ~halts (TM_from_str "1RB1LE_0RC1LG_1LD0RF_1LA0LC_1RC---_0RB1RC_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RG_1RD0LF_1RA0RC_1LC---_0LB1LC_1RC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4614_06 : ~halts (TM_from_str "1RB1LE_1RC0LE_1RD1RA_0LA0RC_0LF0LB_1RG0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RE_1LD1LA_0RA0LC_0RF0RB_1LG0LB_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4614_07 : ~halts (TM_from_str "1RB1LF_0LC1RF_---1LD_0LE0RF_1LA0RD_1RD0LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LF_---1RD_0RE0LF_1RA0LD_1LD0RG_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4614_08 : ~halts (TM_from_str "1RB1LF_1LC0RF_---1LD_1RE1LD_0LF0RB_1RD0LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_---1RD_1LE1RD_0RF0LB_1LD0RG_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4614_09 : ~halts (TM_from_str "1RB1LF_1RC1RB_1LD1RE_0RB0LD_1RA1LE_---0LG_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LB_1RD1LE_0LB0RD_1LA1RE_---0RG_1LD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4614_10 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD1RA_1LE0LA_0LA0LD_1LD---_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1LD1LA_1RE0RA_0RA0RD_1RD---_1LG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4614_11 : ~halts (TM_from_str "1RB1LG_0RC1LE_0RD0LA_1LA1RD_---0LF_1RD1LB_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1RE_0LD0RA_1RA1LD_---0RF_1LD1RB_1RF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4614_12 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LC1LA_1RB0LE_0LD1LF_0RB1LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LD_1RC1RA_1LB0RE_0RD1RF_0LB1RE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4614_13 : ~halts (TM_from_str "1RB1LG_0RC1RF_0LD0LE_1LE1LE_0RF0LC_1RA0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_0RD0RE_1RE1RE_0LF0RC_1LA0LE_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4614_14 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE0LD_0RC1LF_0RF1RC_0LA1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LE0RD_0LC1RF_0LF1LC_0RA1RD_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4614_15 : ~halts (TM_from_str "1RB1LG_1LC0RF_---1LD_0LE1LA_1RF0LE_1LD1RF_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_---1RD_0RE1RA_1LF0RE_1RD1LF_0RC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4614_16 : ~halts (TM_from_str "1RB1LG_1LC1RD_1LE0RD_1RC0RB_1LF0LC_0RC1LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_1RE0LD_1LC0LB_1RF0RC_0LC1RA_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4614_17 : ~halts (TM_from_str "1RB1RA_0LC1RG_1LF0LD_0RE1LC_1LD1RE_1RA0RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LG_1RF0RD_0LE1RC_1RD1LE_1LA0LC_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4614_18 : ~halts (TM_from_str "1RB1RA_1LC1RD_0RD0LC_1RA1LE_0RF1LB_---1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LD_0LD0RC_1LA1RE_0LF1RB_---1LG_1LA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4614_19 : ~halts (TM_from_str "1RB1RA_1LC1RG_1LF1LD_1RA1RE_1LC0RE_0LC1RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_1RF1RD_1LA1LE_1RC0LE_0RC1LE_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4614_20 : ~halts (TM_from_str "1RB1RB_1LC1RE_1LF1LD_0RA0LC_1RA0LD_1RG0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LE_1RF1RD_0LA0RC_1LA0RD_1LG0LA_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4614_21 : ~halts (TM_from_str "1RB1RC_0LC---_1LD0LD_1RE0LC_1RF0RD_1LC1RG_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RD0RD_1LE0RC_1LF0LD_1RC1LG_0LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4614_22 : ~halts (TM_from_str "1RB1RC_1LC---_1RG1LD_1RE0LC_1LG1LF_1LC1LE_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1LG1RD_1LE0RC_1RG1RF_1RC1RE_0LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4614_23 : ~halts (TM_from_str "1RB1RC_1LC---_1RG1LD_1RE0LC_1RC1LF_1LC1LE_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1LG1RD_1LE0RC_1LC1RF_1RC1RE_0LA0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4614_24 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RA0LD_1RE1LD_0RC0LF_0LA1LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LG_1LA0RD_1LE1RD_0LC0RF_0RA1RF_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
