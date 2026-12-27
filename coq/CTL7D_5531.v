(* CTL7D_5531.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5531) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5531_00 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0RE_0LD1RB_1RF0RC_0RB0LA_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1RD0LE_0RD1LB_1LF0LC_0LB0RA_1RG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5531_01 : ~halts (TM_from_str "1RB1LG_0RC0LF_1RD0RG_0RE1RG_1RF---_1LB1LF_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RF_1LD0LG_0LE1LG_1LF---_1RB1RF_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5531_02 : ~halts (TM_from_str "1RB1LG_0RC0RA_1LD1LA_0LE0RE_0RF0LC_0RB1RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_1RD1RA_0RE0LE_0LF0RC_0LB1LA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5531_03 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD1RC_1LE0LA_---0LF_1LA1RF_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_1LD1LC_1RE0RA_---0RF_1RA1LF_0LC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5531_04 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LC_1RB0LE_0LF1LG_1LB0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RC_1LB0RE_0RF1RG_1RB0RC_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5531_05 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LD0LD_1LE1LA_1RF0LF_0LC0RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RD0RD_1RE1RA_1LF0RF_0RC0LA_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5531_06 : ~halts (TM_from_str "1RB1LG_1LC0RF_---0LD_0RD1LE_1RB0LA_1RE1LF_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_---0RD_0LD1RE_1LB0RA_1LE1RF_0RC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5531_07 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE1LD_0LB0LD_1RF---_1RA1RB_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RE1RD_0RB0RD_1LF---_1LA1LB_1LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5531_08 : ~halts (TM_from_str "1RB1LG_1LC1RA_1RE0LD_1RE1LE_1LF0LC_1LA0RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_1LE0RD_1LE1RE_1RF0RC_1RA0LF_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5531_09 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LD1LC_0RE1LA_1LB0RD_0RD1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1RD1RC_0LE1RA_1RB0LD_0LD1LD_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5531_10 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD1RD_0RB0LE_1LA1LC_0LA1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD1LD_0LB0RE_1RA1RC_0RA1LB_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5531_11 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LD1RE_0RD0LC_1RF---_0RB0RF_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1RD1LE_0LD0RC_1LF---_0LB0LF_1LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5531_12 : ~halts (TM_from_str "1RB1LG_1RC1LF_0RD1RA_1LD0RE_0LF1RE_---0LA_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RF_0LD1LA_1RD0LE_0RF1LE_---0RA_1LB1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5531_13 : ~halts (TM_from_str "1RB1RA_0LB1RC_1LD0LF_1RC1LE_0RF1LG_---0RA_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RB1LC_1RD0RF_1LC1RE_0LF1RG_---0LA_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5531_14 : ~halts (TM_from_str "1RB1RA_0LB1RC_1LD0RC_0LF1LE_1LA1LF_0RA0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RB1LC_1RD0LC_0RF1RE_1RA1RF_0LA0RG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5531_15 : ~halts (TM_from_str "1RB1RA_0RC---_0RD0RD_0RE0LA_1LE0LF_0LG0LA_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC---_0LD0LD_0LE0RA_1RE0RF_0RG0RA_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5531_16 : ~halts (TM_from_str "1RB1RA_0RC0LC_1LD1RD_1LE0RC_---1LF_1LG0RC_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RC_1RD1LD_1RE0LC_---1RF_1RG0LC_0LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5531_17 : ~halts (TM_from_str "1RB1RA_1LC0LD_0RF1LD_1RC1LE_0RA0LB_1RE0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_0LF1RD_1LC1RE_0LA0RB_1LE0LG_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5531_18 : ~halts (TM_from_str "1RB1RA_1LC0RA_---1LD_1LA1LE_0LG0LF_0RG0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_---1RD_1RA1RE_0RG0RF_0LG0RD_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5531_19 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_0LE0LF_0RB---_1LC0LG_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_0RE0RF_0LB---_1RC0RG_1RB1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5531_20 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_1LE0LF_0RB---_1LC0LG_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_1RE0RF_0LB---_1RC0RG_1RB1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5531_21 : ~halts (TM_from_str "1RB1RA_1LC1LA_1RE0LD_0RE1LF_0RA---_1LG0LC_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RA_1LE0RD_0LE1RF_0LA---_1RG0RC_1LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5531_22 : ~halts (TM_from_str "1RB1RA_1LC1LE_0LF0LD_0RE0LC_1LD1LF_0RA0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_0RF0RD_0LE0RC_1RD1RF_0LA0RG_---0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5531_23 : ~halts (TM_from_str "1RB1RA_1LC1LF_0LE0LD_0RB0LC_0RA1LG_---0RA_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_0RE0RD_0LB0RC_0LA1RG_---0LA_1RB0LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5531_24 : ~halts (TM_from_str "1RB1RA_1LC1RD_0RA1LD_0RB1LE_1LG0LF_1RC0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LD_0LA1RD_0LB1RE_1RG0RF_1LC0RD_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
