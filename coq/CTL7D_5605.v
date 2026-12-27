(* CTL7D_5605.v — 21 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5605) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5605_00 : ~halts (TM_from_str "1RB1RE_1RC0RE_1LD0LA_1LB0LD_0RB1LF_0LG---_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LE_1RD0RA_1RB0RD_0LB1RF_0RG---_0RC1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5605_01 : ~halts (TM_from_str "1RB1RE_1RC1RG_1RD1LC_0LC1RA_1LB0LF_0RB1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_1LD1RC_0RC1LA_1RB0RF_0LB1RF_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5605_02 : ~halts (TM_from_str "1RB1RF_0LC0LG_1RA1LD_1LE1LC_0RF1LB_1RC0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RG_1LA1RD_1RE1RC_0LF1RB_1LC0LA_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5605_03 : ~halts (TM_from_str "1RB1RF_0LC1LB_1LD0RB_0LE0LG_0RF0RC_1RA0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RB_1RD0LB_0RE0RG_0LF0LC_1LA0RD_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5605_04 : ~halts (TM_from_str "1RB1RF_0RC1LD_1LB1RC_0LE0LB_1LF0LD_1RA1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RD_1RB1LC_0RE0RB_1RF0RD_1LA1RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5605_05 : ~halts (TM_from_str "1RB1RF_1LC0LA_---1LD_1LE0LC_1RA0LG_1LB1RE_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_---1RD_1RE0RC_1LA0RG_1RB1LE_0LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5605_06 : ~halts (TM_from_str "1RB1RF_1LC0LC_0RD1LB_0RD1RE_0RA1RE_1RG0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RC_0LD1RB_0LD1LE_0LA1LE_1LG0RE_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5605_07 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RA0LD_1LE0RA_0LB0LG_0LE---_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1LA0RD_1RE0LA_0RB0RG_0RE---_0RC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5605_08 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RA1LD_0LE0LD_0RC1RA_---0RA_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0LA1RD_0RE0RD_0LC1LA_---0LA_1LD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5605_09 : ~halts (TM_from_str "1RB1RF_1LC0RG_0RA1LD_0LE0LD_0RC1RA_---0RA_1RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LG_0LA1RD_0RE0RD_0LC1LA_---0LA_1LD1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5605_10 : ~halts (TM_from_str "1RB1RF_1LC1LD_---1LD_0RE1LF_1LG0RD_1RE0LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_---1RD_0LE1RF_1RG0LD_1LE0RG_0RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5605_11 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LE1LD_1LC0RC_0RA1LG_1RD0RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_0RE1RD_1RC0LC_0LA1RG_1LD0LD_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5605_12 : ~halts (TM_from_str "1RB1RF_1LC1RA_0RB0LD_1RC1LE_0LB0LC_1RG---_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_0LB0RD_1LC1RE_0RB0RC_1LG---_0LD0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5605_13 : ~halts (TM_from_str "1RB1RF_1LC1RA_0RE0LD_1RD0LB_---0RD_1LG0RA_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_0LE0RD_1LD0RB_---0LD_1RG0LA_0RC0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5605_14 : ~halts (TM_from_str "1RB1RG_0LC1RD_---1LD_1RE0RD_0RA0LF_1LB1LE_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LD_---1RD_1LE0LD_0LA0RF_1RB1RE_1RF1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5605_15 : ~halts (TM_from_str "1RB1RG_0LC1RD_1RB1LC_1RE0LF_1RA1LA_0RA1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LD_1LB1RC_1LE0RF_1LA1RA_0LA1RF_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5605_16 : ~halts (TM_from_str "1RB1RG_1LC0LB_1RD1RC_0RE1RA_1LF0RD_0LA1LB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1LD1LC_0LE1LA_1RF0LD_0RA1RB_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5605_17 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LE1LD_1LB0LD_1LF0RE_0RB---_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0RE1RD_1RB0RD_1RF0LE_0LB---_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5605_18 : ~halts (TM_from_str "1RB1RG_1LC0RF_0LE1LD_0LB0LD_1RA1RE_1RA1RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0RE1RD_0RB0RD_1LA1LE_1LA1LB_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5605_19 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RD0LD_0RE0LC_0RF---_1LA1LF_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LD0RD_0LE0RC_0LF---_1RA1RF_1RF1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5605_20 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_0LB0RC_0RA0RF_0LC0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LE0RD_0RB0LC_0LA0LF_0RC0RA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
