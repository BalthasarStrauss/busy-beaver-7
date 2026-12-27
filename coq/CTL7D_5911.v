(* CTL7D_5911.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5911) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5911_00 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RB1LD_0RB1LF_1RC---_1LG0LC_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LB1RD_0LB1RF_1LC---_1RG0RC_0RE1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5911_01 : ~halts (TM_from_str "1RB0LE_1LC0RB_1LG0LD_1RE0RA_0RE1LF_0LD---_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_1RG0RD_1LE0LA_0LE1RF_0RD---_0RC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5911_02 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LE1LA_0RE1RD_1LF1LC_1RE0RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RE1RA_0LE1LD_1RF1RC_1LE0LG_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5911_03 : ~halts (TM_from_str "1RB0LE_1LC1LF_1RD0RC_1LE1RC_1LB0LF_0RG0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RF_1LD0LC_1RE1LC_1RB0RF_0LG0RA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5911_04 : ~halts (TM_from_str "1RB0LE_1LC1RA_0RD0LD_0RE1LF_1RA0LC_1LE0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_0LD0RD_0LE1RF_1LA0RC_1RE0RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5911_05 : ~halts (TM_from_str "1RB0LE_1LC1RD_1RB0LB_1LA0RD_1RF1LF_1LD0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1LB0RB_1RA0LD_1LF1RF_1RD0RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5911_06 : ~halts (TM_from_str "1RB0LE_1LC1RD_1RC1LD_1LA0RD_0RB1LF_1LB0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1LC1RD_1RA0LD_0LB1RF_1RB0RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5911_07 : ~halts (TM_from_str "1RB0LE_1LC1RE_0LG1LD_1RB1LC_1RA0LF_0RB1LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_0RG1RD_1LB1RC_1LA0RF_0LB1RF_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5911_08 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RE0LD_0RE1LG_0RF---_1RB1RF_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1LE0RD_0LE1RG_0LF---_1LB1LF_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5911_09 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RG_0RF0LE_0LA0LC_1LA0RG_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD1LG_0LF0RE_0RA0RC_1RA0LG_0LB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5911_10 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD---_0LD1RA_1LE0RF_0RG0RB_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD---_0RD1LA_1RE0LF_0LG0LB_0LC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5911_11 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD1RA_1LG1LE_0RB1LF_1LD0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD1LA_1RG1RE_0LB1RF_1RD0RA_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5911_12 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD---_0RF1LA_0RC0LG_1RG1RF_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD---_0LF1RA_0LC0RG_1LG1LF_1LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5911_13 : ~halts (TM_from_str "1RB0LE_1RC1LF_1LD---_0LD1RA_1LE0RF_0RG0RB_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RF_1RD---_0RD1LA_1RE0LF_0LG0LB_0LC0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5911_14 : ~halts (TM_from_str "1RB0LE_1RC1LG_1LD---_1LE0RD_1RF0LB_0LF1RD_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RG_1RD---_1RE0LD_1LF0RB_0RF1LD_1RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5911_15 : ~halts (TM_from_str "1RB0LF_0LC0RE_1RB1LD_1LC1LA_0RC1RE_1LG1RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LE_1LB1RD_1RC1RA_0LC1LE_1RG1LB_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5911_16 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RE0LD_0RB0LA_1RF---_1LD1RG_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LG_1LE0RD_0LB0RA_1LF---_1RD1LG_0LE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5911_17 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1RC_1LE0LA_1LF0RA_0LG1LD_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_0LD1LC_1RE0RA_1RF0LA_0RG1RD_0LB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5911_18 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1LC_1LE1RB_0LA0RA_1LE0LG_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD1RC_1RE1LB_0RA0LA_1RE0RG_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5911_19 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD1LD_1LE---_1RA1LF_1LG0RE_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD1RD_1RE---_1LA1RF_1RG0LE_1RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5911_20 : ~halts (TM_from_str "1RB0LF_0RC0RE_0LD1RA_1RC1LE_0LG1LD_0RC1LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_0RD1LA_1LC1RE_0RG1RD_0LC1RF_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5911_21 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD1LG_1RB1LA_1LC1RE_0RG---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD1RG_1LB1RA_1RC1LE_0LG---_0LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5911_22 : ~halts (TM_from_str "1RB0LF_0RC1RA_0LD1LF_1RE1LG_1LA0RA_0RA1LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_0RD1RF_1LE1RG_1RA0LA_0LA1RC_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5911_23 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD0LG_1LE1RA_1LA0RE_---1LC_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1LD0RG_1RE1LA_1RA0LE_---1RC_1LD1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5911_24 : ~halts (TM_from_str "1RB0LF_1LC0LD_0RD1RC_1LE0RC_1LF---_0LB1LG_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RD_0LD1LC_1RE0LC_1RF---_0RB1RG_0LD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
