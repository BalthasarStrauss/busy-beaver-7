(* CTL7D_5914.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5914) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5914_00 : ~halts (TM_from_str "1RB0LG_1LC1RG_1RA1RD_1RC0LE_1RA1LF_1LA1LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LG_1LA1LD_1LC0RE_1LA1RF_1RA1RE_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5914_01 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD1RF_0RE1LE_1RC1LE_---1RA_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RD1LF_0LE1RE_1LC1RE_---1LA_0LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5914_02 : ~halts (TM_from_str "1RB0LG_1RC1LC_0RD1LE_1LB1RD_0LF0LB_0RF0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RC_0LD1RE_1RB1LD_0RF0RB_0LF0RA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5914_03 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD---_0RG0LE_1LA0LF_1RD1LF_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD---_0LG0RE_1RA0RF_1LD1RF_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5914_04 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RB_0RB0LE_---0LF_1LC1LF_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LB_0LB0RE_---0RF_1RC1RF_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5914_05 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1RG_---1LE_0LD0LF_1LB1LD_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD1LG_---1RE_0RD0RF_1RB1RD_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5914_06 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1RG_0LF0LE_---0RC_1LG1LD_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD1LG_0RF0RE_---0LC_1RG1RD_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5914_07 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1RG_1RD1LE_---0LF_0LG1LD_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD1LG_1LD1RE_---0RF_0RG1RD_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5914_08 : ~halts (TM_from_str "1RB0LG_1RC1RG_1RD0RG_1RE0LB_1LF0LE_0LB0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LG_1LD0LG_1LE0RB_1RF0RE_0RB0RE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5914_09 : ~halts (TM_from_str "1RB0RA_0LC0LD_1LE0RD_1RC1RF_0RA0LB_0LB1RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RD_1RE0LD_1LC1LF_0LA0RB_0RB1LG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5914_10 : ~halts (TM_from_str "1RB0RA_0LC1RA_1LF0LD_0RE1LC_1LB1LE_1LA0LG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LA_1RF0RD_0LE1RC_1RB1RE_1RA0RG_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5914_11 : ~halts (TM_from_str "1RB0RA_0RC0LE_1LD0RG_1LB---_1LF0LE_1RA1LC_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RE_1RD0LG_1RB---_1RF0RE_1LA1RC_1LF1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5914_12 : ~halts (TM_from_str "1RB0RA_0RC0LE_1LD1RA_1LB0LG_1LF0LE_1RA1LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RE_1RD1LA_1RB0RG_1RF0RE_1LA1RD_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5914_13 : ~halts (TM_from_str "1RB0RA_1LC0LG_1LE0LD_1LC---_0LF0LC_1LA0LB_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RG_1RE0RD_1RC---_0RF0RC_1RA0RB_1LF1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5914_14 : ~halts (TM_from_str "1RB0RA_1LC0RB_0RC0LD_1LE---_1RA1LF_0LG0RB_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LB_0LC0RD_1RE---_1LA1RF_0RG0LB_0LE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5914_15 : ~halts (TM_from_str "1RB0RA_1LC0RB_1RD1LA_1LE1RD_0LG0LF_1RB0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LB_1LD1RA_1RE1LD_0RG0RF_1LB0RD_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5914_16 : ~halts (TM_from_str "1RB0RA_1LC1RA_0LB0LD_1LE1LF_1LA0RA_---0LG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0RB0RD_1RE1RF_1RA0LA_---0RG_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5914_17 : ~halts (TM_from_str "1RB0RA_1LC1RA_0RB0LD_1LE0LF_0RA0LD_---1LG_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_0LB0RD_1RE0RF_0LA0RD_---1RG_0RB0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5914_18 : ~halts (TM_from_str "1RB0RA_1LC1RD_0RE0LD_1RA1LE_0LG0RF_0RD0LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LD_0LE0RD_1LA1RE_0RG0LF_0LD0RB_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5914_19 : ~halts (TM_from_str "1RB0RA_1LC1RD_0RE0LD_1RA1LE_0LG0RF_0RG0LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LD_0LE0RD_1LA1RE_0RG0LF_0LG0RB_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5914_20 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE1LF_1LA1LG_0RA0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1RE1RF_1RA1RG_0LA0RB_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5914_21 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE0RA_1LF---_0LC0LE_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RA0RD_1RE0LA_1RF---_0RC0RE_1RB1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5914_22 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE0RA_1LF---_0LC0LE_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RA0RD_1RE0LA_1RF---_0RC0RE_1RD0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5914_23 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE0RC_1LF---_0LC0LE_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RA0RD_1RE0LC_1RF---_0RC0RE_1RA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5914_24 : ~halts (TM_from_str "1RB0RA_1RC---_1LD1RG_1LF0LE_0RB0LD_1RC0RA_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC---_1RD1LG_1RF0RE_0LB0RD_1LC0LA_1LC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
