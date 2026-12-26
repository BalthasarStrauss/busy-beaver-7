(* CTL7D_1157.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1157) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1157_00 : ~halts (TM_from_str "1RB0RC_1LC0RA_0LE1LD_1LC1LF_1RA1LA_1RB0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0RE1RD_1RC1RF_1LA1RA_1LB0RG_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1157_01 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LD1LC_0LE0RA_1LF0LG_1RB1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1RD1RC_0RE0LA_1RF0RG_1LB1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1157_02 : ~halts (TM_from_str "1RB0RC_1LC0RG_1LE1LD_0LB1LC_0RF0LA_---1RA_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1RE1RD_0RB1RC_0LF0RA_---1LA_0RC0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1157_03 : ~halts (TM_from_str "1RB0RC_1LC1LF_0LD0LB_0RE0RA_1RA0LE_0LG0LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RF_0RD0RB_0LE0LA_1LA0RE_0RG0RA_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1157_04 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RD1LD_0RB0LE_0RA1LF_0LA0LG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1LD1RD_0LB0RE_0LA1RF_0RA0RG_0LF---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1157_05 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RA1LD_0RE1LF_0LB0LD_1LG0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_1LA1RD_0LE1RF_0RB0RD_1RG0RC_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1157_06 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RA1LD_0RE1LF_0LB0LD_1LG0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_1LA1RD_0LE1RF_0RB0RD_1RG0RC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1157_07 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RA0LD_1RA0LG_0RF---_0LA1RD_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_1LA0RD_1LA0RG_0LF---_0RA1LD_1LB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1157_08 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RF0RD_1RC0LE_1LD0LE_1LD0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1LF0LD_1LC0RE_1RD0RE_1RD0LA_0LD---") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1157_09 : ~halts (TM_from_str "1RB0RC_1RC---_0RD0LF_1LE1RA_1LF0LF_1RG0LE_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_0LD0RF_1RE1LA_1RF0RF_1LG0RE_0LD0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1157_10 : ~halts (TM_from_str "1RB0RC_1RC---_1LC1LD_1RF0LE_0LD1LC_0RD1RG_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RC1RD_1LF0RE_0RD1RC_0LD1LG_0LD0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1157_11 : ~halts (TM_from_str "1RB0RC_1RC0LA_0LD0RE_1LB1LD_0LA1RF_---1RG_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RA_0RD0LE_1RB1RD_0RA1LF_---1LG_1LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1157_12 : ~halts (TM_from_str "1RB0RC_1RC0LA_1LD0RE_0LB0LA_0RF0RD_1LA1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RA_1RD0LE_0RB0RA_0LF0LD_1RA1LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1157_13 : ~halts (TM_from_str "1RB0RC_1RC0LE_1RD0RG_1LB0RE_0LA0LF_0LD0LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RE_1LD0LG_1RB0LE_0RA0RF_0RD0RB_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1157_14 : ~halts (TM_from_str "1RB0RC_1RC1LD_1LA0RD_0LE1LD_1RF0LF_0RC1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RD_1RA0LD_0RE1RD_1LF0RF_0LC1RG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1157_15 : ~halts (TM_from_str "1RB0RC_1RC1RF_1LC1LD_1RB0LE_1LD1LG_1LF0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LF_1RC1RD_1LB0RE_1RD1RG_1RF0LA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1157_16 : ~halts (TM_from_str "1RB0RD_0LC---_1LE1RD_1LC1LE_1RF0LD_0LF0RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC---_1RE1LD_1RC1RE_1LF0RD_0RF0LG_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1157_17 : ~halts (TM_from_str "1RB0RD_0LC---_1RD1LD_0LE1LD_1RF0LF_0RG1LA_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC---_1LD1RD_0RE1RD_1LF0RF_0LG1RA_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1157_18 : ~halts (TM_from_str "1RB0RD_0LC1RD_---1RD_1LE1RG_0LA0LF_1RG0LG_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LD_---1LD_1RE1LG_0RA0RF_1LG0RG_0LD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1157_19 : ~halts (TM_from_str "1RB0RD_0RC---_0RD0RG_1RE0RC_1LF0RG_1LG1LE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_0LD0LG_1LE0LC_1RF0LG_1RG1RE_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1157_20 : ~halts (TM_from_str "1RB0RD_0RC1RB_1LD1RA_0RE0LF_---1RC_1LF0LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LB_1RD1LA_0LE0RF_---1LC_1RF0RG_1RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1157_21 : ~halts (TM_from_str "1RB0RD_1LB0LC_0LD1LF_1RE0LF_0RA0RE_1LC1LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RB0RC_0RD1RF_1LE0RF_0LA0LE_1RC1RG_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1157_22 : ~halts (TM_from_str "1RB0RD_1LC---_0LF0RD_1LB0RE_1LB1RG_0LG1LC_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RF0LD_1RB0LE_1RB1LG_0RG1RC_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1157_23 : ~halts (TM_from_str "1RB0RD_1LC---_1LC0LD_1LE0LD_1LF0LF_0RG1RF_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1RC0RD_1RE0RD_1RF0RF_0LG1LF_0LC1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1157_24 : ~halts (TM_from_str "1RB0RD_1LC0LF_0LD0LC_1RE1LC_1LF1RG_0RA1RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RF_0RD0RC_1LE1RC_1RF1LG_0LA1LF_0RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
