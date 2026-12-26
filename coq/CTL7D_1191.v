(* CTL7D_1191.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1191) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1191_00 : ~halts (TM_from_str "1RB1LF_0RC1RF_0RD---_1LD0LE_1RA0LA_1RG0LE_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LF_0LD---_1RD0RE_1LA0RA_1LG0RE_1LB0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1191_01 : ~halts (TM_from_str "1RB1LF_0RC1RF_0RD1RA_1LE0RE_1LA---_0RC0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LF_0LD1LA_1RE0LE_1RA---_0LC0RG_0RA1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1191_02 : ~halts (TM_from_str "1RB1LF_0RC1RF_1LB1RD_1RE0RA_1LA0RG_1RD0LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LF_1RB1LD_1LE0LA_1RA0LG_1LD0RF_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1191_03 : ~halts (TM_from_str "1RB1LF_0RC1RF_1LD0RD_0LE1LD_0RA1LA_1RG1LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LF_1RD0LD_0RE1RD_0LA1RA_1LG1RC_---1LB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1191_04 : ~halts (TM_from_str "1RB1LF_0RC1RF_1RD0RG_0LE0LC_1LA1LD_0RB0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LF_1LD0LG_0RE0RC_1RA1RD_0LB0RD_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1191_05 : ~halts (TM_from_str "1RB1LF_0RC1RG_0LD1RD_1LE0LE_1RF0LD_1RA1RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_0RD1LD_1RE0RE_1LF0RD_1LA1LB_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1191_06 : ~halts (TM_from_str "1RB1LF_0RC1RG_0LD1RF_1RE0RG_1LA0RF_1LA0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_0RD1LF_1LE0LG_1RA0LF_1RA0RA_---1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1191_07 : ~halts (TM_from_str "1RB1LF_0RC1RG_1LD---_1LE1RG_0LF0LE_1RF1LD_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_1RD---_1RE1LG_0RF0RE_1LF1RD_1LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1191_08 : ~halts (TM_from_str "1RB1LF_0RC1RG_1LD0LA_1LE---_1LG0RA_1LC1LA_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_1RD0RA_1RE---_1RG0LA_1RC1RA_0LB0RF") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1191_09 : ~halts (TM_from_str "1RB1LF_0RC1RG_1LD0LC_0LE0LB_0RA1RF_0LC---_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_1RD0RC_0RE0RB_0LA1LF_0RC---_1RB0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1191_10 : ~halts (TM_from_str "1RB1LF_0RC1RG_1LD0RF_1LE0LA_0LF1RE_1RB0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_1RD0LF_1RE0RA_0RF1LE_1LB0RD_1LC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1191_11 : ~halts (TM_from_str "1RB1LF_0RC1RG_1LD1RB_1LE1LA_---0RA_0LA1LC_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_1RD1LB_1RE1RA_---0LA_0RA1RC_1LA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1191_12 : ~halts (TM_from_str "1RB1LF_0RC1RG_1LD1RB_1LE1LA_0LA1RA_1RC0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_1RD1LB_1RE1RA_0RA1LA_1LC0RD_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1191_13 : ~halts (TM_from_str "1RB1LF_0RC1RG_1LD1RB_1LE1LA_0LA1RE_1RC0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_1RD1LB_1RE1RA_0RA1LE_1LC0RD_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1191_14 : ~halts (TM_from_str "1RB1LF_0RC1RG_1RD---_1RE0RB_1LA0RF_1RD0LG_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_1LD---_1LE0LB_1RA0LF_1LD0RG_1LF0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1191_15 : ~halts (TM_from_str "1RB1LF_0RC1RG_1RD0RF_1RE1LA_0LD---_1LA0LD_0RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_1LD0LF_1LE1RA_0RD---_1RA0RD_0LC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1191_16 : ~halts (TM_from_str "1RB1LF_0RC1RG_1RD1RA_0RE1RE_1LE1RC_0LA0LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_1LD1LA_0LE1LE_1RE1LC_0RA0RF_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1191_17 : ~halts (TM_from_str "1RB1LF_0RC1RG_1RD1RB_0RE---_0LF1LF_1LA1LE_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_1LD1LB_0LE---_0RF1RF_1RA1RE_1LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1191_18 : ~halts (TM_from_str "1RB1LF_0RC1RG_1RD1RB_1LE---_0LF1LF_1LA1LE_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_1LD1LB_1RE---_0RF1RF_1RA1RE_1LF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1191_19 : ~halts (TM_from_str "1RB1LF_0RC1RG_1RD1RB_1RE---_0LF1LF_1LA1LE_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_1LD1LB_1LE---_0RF1RF_1RA1RE_1LF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1191_20 : ~halts (TM_from_str "1RB1LF_1LB0LC_1RD0LA_0RE1RE_1LA1RD_0LG0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB0RC_1LD0RA_0LE1LE_1RA1LD_0RG0RA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1191_21 : ~halts (TM_from_str "1RB1LF_1LB0LC_1RD0LA_0RE1RE_1LA1RD_1LG0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB0RC_1LD0RA_0LE1LE_1RA1LD_1RG0RA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1191_22 : ~halts (TM_from_str "1RB1LF_1LB0LC_1RD0LD_1RE0LG_1LA0LF_1RD0RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB0RC_1LD0RD_1LE0RG_1RA0RF_1LD0LC_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1191_23 : ~halts (TM_from_str "1RB1LF_1LB0LC_1RD0LD_1RE1LG_1LA0LF_0LC0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB0RC_1LD0RD_1LE1RG_1RA0RF_0RC0LC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1191_24 : ~halts (TM_from_str "1RB1LF_1LB0RC_0LD1RD_1RE1RB_1LA---_1RD0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB0LC_0RD1LD_1LE1LB_1RA---_1LD0RG_1RF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
