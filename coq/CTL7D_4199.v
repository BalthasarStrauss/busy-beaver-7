(* CTL7D_4199.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4199) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4199_00 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RE_1LA0LA_1RF---_1LA1RG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LE_1RA0RA_1LF---_1RA1LG_1LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4199_01 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RE_1LA0LA_1RF---_1LG1RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LE_1RA0RA_1LF---_1RG1LG_1LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4199_02 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD0LE_0RE1LF_0LF0RG_1LA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD0RE_0LE1RF_0RF0LG_1RA0RE_0LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4199_03 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD0LF_1LA0LE_1LG1LD_1LA0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD0RF_1RA0RE_1RG1RD_1RA0RG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4199_04 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD1RF_1LA0LA_1RB---_0RG1RC_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD1LF_1RA0RA_1LB---_0LG1LC_0RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4199_05 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RC_0LA0LE_1LF1RC_0LG1RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LC_0RA0RE_1RF1LC_0RG1LE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4199_06 : ~halts (TM_from_str "1RB0LD_1RC0RF_1RD0RD_1LA0LE_1RG1LD_1LG1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1LD0LD_1RA0RE_1LG1RD_1RG1LA_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4199_07 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0RF_1RE0LA_1RB1RC_1RE1RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD0LF_1LE0RA_1LB1LC_1LE1LA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4199_08 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA0RE_0RC1LE_0LF0RB_0RG---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA0LE_0LC1RE_0RF0LB_0LG---_0RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4199_09 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LA0RB_1LF1LE_0LA1LD_---1LG_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RA0LB_1RF1RE_0RA1RD_---1RG_1LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4199_10 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0LG_1LE0LE_1RG0LF_1LE0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0RG_1RE0RE_1LG0RF_1RE0RA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4199_11 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RE_1RA0LA_0RF1RG_1LA0LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LE_1LA0RA_0LF1LG_1RA0RG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4199_12 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RF_1RE0LA_1RB---_1RG1RE_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LF_1LE0RA_1LB---_1LG1LE_1RB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4199_13 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RF_1RE0LA_1RB0LB_1RE0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LF_1LE0RA_1LB0RB_1LE0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4199_14 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LD0RF_0RE0LA_0LF1RC_1RE1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RD0LF_0LE0RA_0RF1LC_1LE1LA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4199_15 : ~halts (TM_from_str "1RB0LD_1RC1RG_1RD0LB_1LE0LC_---0LF_1LA1LF_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1LD0RB_1RE0RC_---0RF_1RA1RF_0LB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4199_16 : ~halts (TM_from_str "1RB0LE_0LC---_1RF1RD_1LA1RG_0RB0LA_1RD0RB_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC---_1LF1LD_1RA1LG_0LB0RA_1LD0LB_1RD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4199_17 : ~halts (TM_from_str "1RB0LE_0LC0LB_1LC1LD_1RA0LA_1LD1RF_0RG---_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RB_1RC1RD_1LA0RA_1RD1LF_0LG---_1LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4199_18 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LC1LA_1RA0RD_1LF0LG_1LE0LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LD_1RC1RA_1LA0LD_1RF0RG_1RE0RA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4199_19 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LE1LA_0RC1LD_1LF0LG_1LA1RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LD_1RE1RA_0LC1RD_1RF0RG_1RA1LD_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4199_20 : ~halts (TM_from_str "1RB0LE_0LC1LG_1LE1LD_1LB1LA_1RF0LF_0RA1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RG_1RE1RD_1RB1RA_1LF0RF_0LA1RF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4199_21 : ~halts (TM_from_str "1RB0LE_0RC---_0RD1RE_0RE0RF_1RF0LD_1LG1RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_0LD1LE_0LE0LF_1LF0RD_1RG1LA_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4199_22 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1LE_0LA0RA_0RF0LG_1LC1RE_0LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD1RE_0RA0LA_0LF0RG_1RC1LE_0RB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4199_23 : ~halts (TM_from_str "1RB0LE_0RC---_1RD0RF_0RE0RB_1LF1LG_0LA0RA_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD0LF_0LE0LB_1RF1RG_0RA0LA_0RE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4199_24 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RB_0RE0RB_1LF1LG_0LA0RA_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD1LB_0LE0LB_1RF1RG_0RA0LA_0RE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
