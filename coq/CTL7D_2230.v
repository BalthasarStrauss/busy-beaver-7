(* CTL7D_2230.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2230) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2230_00 : ~halts (TM_from_str "1RB0LF_0RC1RC_1LD0RG_1LE1LB_---0LF_1LA0LA_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LC_1RD0LG_1RE1RB_---0RF_1RA0RA_0RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2230_01 : ~halts (TM_from_str "1RB0LF_0RC1RG_1RD0RF_1RE1RB_0LA0RA_1LE1LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1LD0LF_1LE1LB_0RA0LA_1RE1RA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2230_02 : ~halts (TM_from_str "1RB0LF_1LB0RC_1LA0RD_0LE0LG_1RC---_1RE1LD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB0LC_1RA0LD_0RE0RG_1LC---_1LE1RD_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2230_03 : ~halts (TM_from_str "1RB0LF_1LB0RC_1RE0LD_1RC---_1LA0RA_1LG0LG_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB0LC_1LE0RD_1LC---_1RA0LA_1RG0RG_1LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2230_04 : ~halts (TM_from_str "1RB0LF_1LC---_1RD0LC_0RE0LA_1RB0RF_1RG1LF_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1LD0RC_0LE0RA_1LB0LF_1LG1RF_1RA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2230_05 : ~halts (TM_from_str "1RB0LF_1LC---_1RE1LD_1RE0LA_1RF0RC_1LC0RG_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1LE1RD_1LE0RA_1LF0LC_1RC0LG_0RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2230_06 : ~halts (TM_from_str "1RB0LF_1LC0LE_0RE1RD_0LG0RC_1LB0RA_1LD---_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_0LE1LD_0RG0LC_1RB0LA_1RD---_0RA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2230_07 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RD0LB_0RF1RE_0RF---_1LG1RG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1LD0RB_0LF1LE_0LF---_1RG1LG_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2230_08 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RE0RD_---1LE_1LA0RG_1RC1LF_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1LE0LD_---1RE_1RA0LG_1LC1RF_1LD1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2230_09 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LF1LD_0LE0LG_1RA1RE_1RE0LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1RF1RD_0RE0RG_1LA1LE_1LE0RB_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2230_10 : ~halts (TM_from_str "1RB0LF_1LC0RD_---1LA_0RA0LE_1LA0LG_1RD1LF_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_---1RA_0LA0RE_1RA0RG_1LD1RF_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2230_11 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_0RE1RF_0LB1RE_1RB1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_0LE1LF_0RB1LE_1LB1LG_0LC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2230_12 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE0RB_1RC1LA_1LA0LC_0RC0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE0LB_1LC1RA_1RA0RC_0LC0RG_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2230_13 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LE0RD_0RB1LA_1LA---_1LG0LD_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RE0LD_0LB1RA_1RA---_1RG0RD_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2230_14 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LF1LD_0LE0RG_0RC---_1LG1RG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RF1RD_0RE0LG_0LC---_1RG1LG_1LA0RB") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2230_15 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LB_1LE0LG_0RA0LB_1RE---_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RB_1RE0RG_0LA0RB_1LE---_1LD---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2230_16 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RG0LD_1LA0LC_0RA---_1LC1LG_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LG0RD_1RA0RC_0LA---_1RC1RG_0LA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2230_17 : ~halts (TM_from_str "1RB0LF_1LC0RG_---0LD_0RE1LG_1RA0LB_0LE0LG_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_---0RD_0LE1RG_1LA0RB_0RE0RG_1LD1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2230_18 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LD0LB_1RE---_0RF1RA_1RB0LD_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_0RD0RB_1LE---_0LF1LA_1LB0RD_1RB0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2230_19 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LD1LB_1RE1LE_0LB1LA_1RG---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1RD1RB_1LE1RE_0RB1RA_1LG---_0LA0RB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2230_20 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RA0LD_0LC0LE_1LF---_1LA0LG_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1LA0RD_0RC0RE_1RF---_1RA0RG_1LB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2230_21 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RE0LD_1LC0LC_1RA0RF_1LF1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1LE0RD_1RC0RC_1LA0LF_1RF1LE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2230_22 : ~halts (TM_from_str "1RB0LF_1LC1LB_---1LD_1LE1LG_0RF1RA_1LB1RE_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RB_---1RD_1RE1RG_0LF1LA_1RB1LE_0RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2230_23 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LA1LA_1RA0RE_0RC---_0LG0LA_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RA1RA_1LA0LE_0LC---_0RG0RA_1LD1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2230_24 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LA1LB_0RG0LE_1LD0LA_0LE---_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RA1RB_0LG0RE_1RD0RA_0RE---_0LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
