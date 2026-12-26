(* CTL7D_1957.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1957) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1957_00 : ~halts (TM_from_str "1RB1RD_1LC1LB_1LD0LB_0RA1RE_0LF1RF_0RG1RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1RD0RB_0LA1LE_0RF1LF_0LG1LD_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1957_01 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RD0LB_0RA1RE_0LF1RF_0RG1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LD0RB_0LA1LE_0RF1LF_0LG1LD_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1957_02 : ~halts (TM_from_str "1RB1RD_1LC1LE_1LD0LB_0RA1RB_1RA0LF_1LG0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_1RD0RB_0LA1LB_1LA0RF_1RG0RC_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1957_03 : ~halts (TM_from_str "1RB1RD_1LC1RD_0LF0LD_1RE0RB_1RA1LG_1LE0LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LD_0RF0RD_1LE0LB_1LA1RG_1RE0RC_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1957_04 : ~halts (TM_from_str "1RB1RD_1LC1RE_1LG0RA_1LB0LF_1RA1LF_1LD0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1RG0LA_1RB0RF_1LA1RF_1RD0LE_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1957_05 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1957_06 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RA1RA_1LE0RC_1RF0LF_0RG0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1LA1LA_1RE0LC_1LF0RF_0LG0RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1957_07 : ~halts (TM_from_str "1RB1RD_1RC0LF_1RD1RE_1LE1RG_---1LF_1LC0LB_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_1LD1LE_1RE1LG_---1RF_1RC0RB_0LC1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1957_08 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LD0RA_1RG0LE_0LA0LF_1LA0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LB_1RD0LA_1LG0RE_0RA0RF_1RA0RD_1RE---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1957_09 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LA0LE_---1LE_0LC0LC_1RG0RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_1RA0RE_---1RE_0RC0RC_1LG0LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1957_10 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LA0LD_---1LE_1LF0LE_1LA0LF_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RA0RD_---1RE_1RF0RE_1RA0RF_1LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1957_11 : ~halts (TM_from_str "1RB1RD_1RC1LB_0RD0LF_1LE1RG_1LF---_1LC0LC_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RB_0LD0RF_1RE1LG_1RF---_1RC0RC_1LA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1957_12 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LD---_0RB1LE_1LA0LE_0RE0RG_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LF_1RD---_0LB1RE_1RA0RE_0LE0LG_0LD1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1957_13 : ~halts (TM_from_str "1RB1RE_0LC---_1LD1RC_1RE0LE_1LC0RF_1LB1RG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1RD1LC_1LE0RE_1RC0LF_1RB1LG_1RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1957_14 : ~halts (TM_from_str "1RB1RE_0LC0RG_1RA0LD_1LC0LF_1RF1RG_1RC1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LG_1LA0RD_1RC0RF_1LF1LG_1LC1RD_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1957_15 : ~halts (TM_from_str "1RB1RE_0RC0LA_1LD1RB_1LE1LD_1RB1LF_0LD0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RA_1RD1LB_1RE1RD_1LB1RF_0RD0RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1957_16 : ~halts (TM_from_str "1RB1RE_0RC0RD_1RD1RG_0LA0RF_1LF---_0LA0LF_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LD_1LD1LG_0RA0LF_1RF---_0RA0RF_1RD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1957_17 : ~halts (TM_from_str "1RB1RE_1LB0LC_1RD0LD_0RE1LG_1LF1RD_0LA0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB0RC_1LD0RD_0LE1RG_1RF1LD_0RA0LC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1957_18 : ~halts (TM_from_str "1RB1RE_1LC---_1RE1LD_0LC0RF_0RA0LD_1RG1LC_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1LE1RD_0RC0LF_0LA0RD_1LG1RC_0RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1957_19 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LD0LC_1RD1LB_0RF0RG_1RA0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0RD0RC_1LD1RB_0LF0LG_1LA0RE_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1957_20 : ~halts (TM_from_str "1RB1RE_1LC0LB_1RD0LB_0RF1LA_1RG0RC_0RG0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RB_1LD0RB_0LF1RA_1LG0LC_0LG0RE_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1957_21 : ~halts (TM_from_str "1RB1RE_1LC0LC_1RD0LB_0RA1RD_1LF---_0RG1RF_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1LD0RB_0LA1LD_1RF---_0LG1LF_0LB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1957_22 : ~halts (TM_from_str "1RB1RE_1LC0LE_1RD0LB_1RA0RB_1RF1LB_1RG---_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RE_1LD0RB_1LA0LB_1LF1RB_1LG---_0LC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1957_23 : ~halts (TM_from_str "1RB1RE_1LC0LG_1LE1LD_0RA1LB_1RA0LF_---0LC_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RG_1RE1RD_0LA1RB_1LA0RF_---0RC_1RD0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1957_24 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LG0LD_1LE1RB_1RA1LF_0LD0LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RG0RD_1RE1LB_1LA1RF_0RD0RB_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
