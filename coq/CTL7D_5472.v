(* CTL7D_5472.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5472) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5472_00 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LF1LD_1RE1LE_1LB0LF_1RA0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RF1RD_1LE1RE_1RB0RF_1LA0RC_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5472_01 : ~halts (TM_from_str "1RB0RG_1LC0RF_0LA0LD_1LE1RB_0RB0LC_1RB1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_0RA0RD_1RE1LB_0LB0RC_1LB1LA_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5472_02 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1LE1RE_1LF0LC_1LG0RC_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_---0RD_1RE1LE_1RF0RC_1RG0LC_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5472_03 : ~halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1LE1RE_1LF0LC_1LG0RC_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_---0RD_1RE1LE_1RF0RC_1RG0LC_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5472_04 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RD0LD_1LC1LE_1LF0LC_1LG---_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0LD0RD_1RC1RE_1RF0RC_1RG---_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5472_05 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RE0LD_0LE0LC_1RF1LB_1RB---_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0LE0RD_0RE0RC_1LF1RB_1LB---_0LF0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5472_06 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LE0LD_0RA1LE_1RF0LC_1LD0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RE0RD_0LA1RE_1LF0RC_1RD0LE_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5472_07 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LG0LD_1LE0LF_0RB0LE_---0LG_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RG0RD_1RE0RF_0LB0RE_---0RG_0RA0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5472_08 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RF1LD_0RE1LE_1LB0LC_1LA0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LB_0LF1RD_0LE1RE_1RB0RC_1RA0LA_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5472_09 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0LE_1LC0RC_0LE1LF_0LF1RA_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1LD0RE_1RC0LC_0RE1RF_0RF1LA_0LG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5472_10 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LB1RA_1LC0LE_1RF1LD_1RB---_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1RB1LA_1RC0RE_1LF1RD_1LB---_0RE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5472_11 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD1RF_1LE1LB_0RF0LD_1RC1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_1RD1LF_1RE1RB_0LF0RD_1LC1LA_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5472_12 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD---_---0LE_0LE1RA_1LF0RA_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD---_---0RE_0RE1LA_1RF0LA_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5472_13 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD---_1RB0LE_0LE1RA_1LF0RA_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD---_1LB0RE_0RE1LA_1RF0LA_1RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5472_14 : ~halts (TM_from_str "1RB0RG_1RC0RG_1LD---_0RF1LE_0LD1LD_0LG0RG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LG_1RD---_0LF1RE_0RD1RD_0RG0LG_1LA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5472_15 : ~halts (TM_from_str "1RB0RG_1RC1RF_1LD1RF_1LB0LE_0RF0LD_1RA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1RD1LF_1RB0RE_0LF0RD_1LA1LG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5472_16 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RD1RE_1RA1RG_0RA0LF_0RC1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LD1LE_1LA1LG_0LA0RF_0LC1RF_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5472_17 : ~halts (TM_from_str "1RB1LA_0LC0RF_---1RD_0RE0RB_1LE0LA_0RD0LG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LF_---1LD_0LE0LB_1RE0RA_0LD0RG_1RG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5472_18 : ~halts (TM_from_str "1RB1LA_1LA0RC_0RD0RB_1LD1LE_1LF---_0LF0RG_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA0LC_0LD0LB_1RD1RE_1RF---_0RF0LG_1RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5472_19 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RB0LD_0LE0LF_0RC1LD_0LA0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LB0RD_0RE0RF_0LC1RD_0RA0RG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5472_20 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RG0LD_0LE0LC_0RF1LD_1LE0RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LG0RD_0RE0RC_0LF1RD_1RE0LB_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5472_21 : ~halts (TM_from_str "1RB1LA_1LC0RB_1LF0LD_0RE1RA_1RA0RG_0LC1LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LB_1RF0RD_0LE1LA_1LA0LG_0RC1RD_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5472_22 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD1LF_1RE0RC_0LA1LB_0RD1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD1RF_1LE0LC_0RA1RB_0LD1RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5472_23 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RD_1LF0LA_1RF0LB_0RG0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LD_1RF0RA_1LF0RB_0LG0LD_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5472_24 : ~halts (TM_from_str "1RB1LB_0LC0LB_0RF1RD_1RE1LC_1LA0RA_0RD1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RB_0LF1LD_1LE1RC_1RA0LA_0LD1LG_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
