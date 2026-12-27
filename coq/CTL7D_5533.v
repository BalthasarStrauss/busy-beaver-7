(* CTL7D_5533.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5533) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5533_00 : ~halts (TM_from_str "1RB1RE_0RC0LE_1LD0RG_0LA1LF_0LD---_1LB0LC_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RE_1RD0LG_0RA1RF_0RD---_1RB0RC_1RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5533_01 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LD---_0LD1RA_1LE1LF_0RG0RF_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RD_1RD---_0RD1LA_1RE1RF_0LG0LF_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5533_02 : ~halts (TM_from_str "1RB1RE_0RC1LD_1LD1LF_0LD1RA_1LF---_1LE1LG_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RD_1RD1RF_0RD1LA_1RF---_1RE1RG_0LC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5533_03 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RA1LD_1LB0LD_0RD1RE_1LG0RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LA1RD_1RB0RD_0LD1LE_1RG0LC_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5533_04 : ~halts (TM_from_str "1RB1RE_1LC0LG_0LB1RD_1RA0LA_1RF---_1LB0RF_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RG_0RB1LD_1LA0RA_1LF---_1RB0LF_0LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5533_05 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RB1LD_1LB0LG_0LG1RF_---1RB_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0LB1RD_1RB0RG_0RG1LF_---1LB_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5533_06 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LB0LD_0RE0RG_1RF1RC_---1RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_0RB0RD_0LE0LG_1LF1LC_---1LG_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5533_07 : ~halts (TM_from_str "1RB1RE_1LC1RB_0LB1LD_0RA1RG_---1RF_1RG1RA_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0RB1RD_0LA1LG_---1LF_1LG1LA_1RB0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5533_08 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LA0RD_1RA1RC_0RG1LF_1LE0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RA0LD_1LA1LC_0LG1RF_1RE0RF_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5533_09 : ~halts (TM_from_str "1RB1RE_1RC0RF_0RD1LC_0LE0RB_1LF1RA_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LF_0LD1RC_0RE0LB_1RF1LA_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5533_10 : ~halts (TM_from_str "1RB1RE_1RC0RG_1RD1LC_0LC1RA_0RC0LF_0RB1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LG_1LD1RC_0RC1LA_0LC0RF_0LB1RF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5533_11 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD0LC_1RA1LC_0LF0RE_1RA0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_1RD0RC_1LA1RC_0RF0LE_1LA0LA_---0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5533_12 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD0LC_1RA1LC_0LF0RE_1RA0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_1RD0RC_1LA1RC_0RF0LE_1LA0LA_---0RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5533_13 : ~halts (TM_from_str "1RB1RF_0LB1LC_0LD0LG_0LE---_1LF1LA_1RA0RF_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RB1RC_0RD0RG_0RE---_1RF1RA_1LA0LF_1RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5533_14 : ~halts (TM_from_str "1RB1RF_0LC---_1LD1RD_1LE0RF_0LB1RA_1LG0RG_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1RD1LD_1RE0LF_0RB1LA_1RG0LG_1RC0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5533_15 : ~halts (TM_from_str "1RB1RF_0LC1LG_0RE0LD_1RA1LB_1LD1RA_1LC0RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1RG_0LE0RD_1LA1RB_1RD1LA_1RC0LF_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5533_16 : ~halts (TM_from_str "1RB1RF_0RC1LB_1LD1RA_1LE1LG_0LC1RA_1LC0RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RB_1RD1LA_1RE1RG_0RC1LA_1RC0LF_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5533_17 : ~halts (TM_from_str "1RB1RF_1LC---_0RE1LD_1LE0LD_1RA0LG_0RC0RD_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0LE1RD_1RE0RD_1LA0RG_0LC0LD_0LE1RF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5533_18 : ~halts (TM_from_str "1RB1RF_1LC---_1LD1LC_1LE1RD_0RF0LG_0RA0LE_0RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_1RD1RC_1RE1LD_0LF0RG_0LA0RE_0LC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5533_19 : ~halts (TM_from_str "1RB1RF_1LC0RF_1LE1LD_0LC---_1RA0RA_1LG0RA_0RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_1RE1RD_0RC---_1LA0LA_1RG0LA_0LG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5533_20 : ~halts (TM_from_str "1RB1RF_1LC1RB_0RE1LD_1LB0LC_0RB0RA_---0RG_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_0LE1RD_1RB0RC_0LB0LA_---0LG_1RD1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5533_21 : ~halts (TM_from_str "1RB1RF_1LC1RB_1RA1LD_0LE0LC_0RC0RG_0RE0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_1LA1RD_0RE0RC_0LC0LG_0LE0LA_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5533_22 : ~halts (TM_from_str "1RB1RF_1LC1RF_0LG0LD_0LE0RD_0RF1LG_0RA---_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LF_0RG0RD_0RE0LD_0LF1RG_0LA---_1LB0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5533_23 : ~halts (TM_from_str "1RB1RF_1LC1RG_---1LD_1LE0LD_0RE0RA_1LF1LB_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_---1RD_1RE0RD_0LE0LA_1RF1RB_1LD1LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5533_24 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LD1LF_1RB1LE_0RG0LC_1RD0RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LA_1RD1RF_1LB1RE_0LG0RC_1LD0LE_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
