(* CTL7D_1606.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1606) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1606_00 : ~halts (TM_from_str "1RB1RE_1LC0LG_1RA0LD_1LB0LB_0RC1RF_0LB1LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RG_1LA0RD_1RB0RB_0LC1LF_0RB1RC_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1606_01 : ~halts (TM_from_str "1RB1RE_1LC0LG_1RA0LD_1RE0LF_1RC1LC_---0LB_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RG_1LA0RD_1LE0RF_1LC1RC_---0RB_1RC0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1606_02 : ~halts (TM_from_str "1RB1RE_1LC0LG_1RC0LD_0LC1RE_0RA1LF_---0LG_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RG_1LC0RD_0RC1LE_0LA1RF_---0RG_1RD1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1606_03 : ~halts (TM_from_str "1RB1RE_1LC0LG_1RD0LB_0LE0RC_0LD0RF_1RG---_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RG_1LD0RB_0RE0LC_0RD0LF_1LG---_1RB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1606_04 : ~halts (TM_from_str "1RB1RE_1LC0RA_---0LD_0LE0LB_1RF1LD_1RA1RG_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_---0RD_0RE0RB_1LF1RD_1LA1LG_1RA1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1606_05 : ~halts (TM_from_str "1RB1RE_1LC0RA_---0LD_1LA0LF_0RB1LD_1RB0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_---0RD_1RA0RF_0LB1RD_1LB0RG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1606_06 : ~halts (TM_from_str "1RB1RE_1LC0RA_---0LD_1LA0LF_0RG1LD_1RB0LG_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_---0RD_1RA0RF_0LG1RD_1LB0RG_0RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1606_07 : ~halts (TM_from_str "1RB1RE_1LC0RA_---0LD_1LA1LD_0LB0RF_0LA0LG_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_---0RD_1RA1RD_0RB0LF_0RA0RG_1RF0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1606_08 : ~halts (TM_from_str "1RB1RE_1LC0RA_---0LD_1RE0LE_1RF1LC_1LG1LB_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_---0RD_1LE0RE_1LF1RC_1RG1RB_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1606_09 : ~halts (TM_from_str "1RB1RE_1LC0RA_---1LD_0LE1LB_1LA1RF_0RG1LB_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_---1RD_0RE1RB_1RA1LF_0LG1RB_0LE0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1606_10 : ~halts (TM_from_str "1RB1RE_1LC0RA_---1LD_1LA0LF_0RG0LD_0RD1LD_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_---1RD_1RA0RF_0LG0RD_0LD1RD_1RB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1606_11 : ~halts (TM_from_str "1RB1RE_1LC0RA_---1LD_1LA1LG_0RD0LF_1LC1LA_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_---1RD_1RA1RG_0LD0RF_1RC1RA_0RD0RE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1606_12 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LB0LD_1LE---_1LF0LB_1LG1LE_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RB0RD_1RE---_1RF0RB_1RG1RE_1RA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1606_13 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LD0LD_1LA0LG_1LF0LB_0LD0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RD0RD_1RA0RG_1RF0RB_0RD0RE_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1606_14 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LD0LD_1LA0LG_1LF0LB_0LD0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RD0RD_1RA0RG_1RF0RB_0RD0RE_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1606_15 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LE0LD_1LA0LG_1LF0LB_0LD0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RE0RD_1RA0RG_1RF0RB_0RD0RE_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1606_16 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LE0RD_---1LB_0RF0LG_1LA0RC_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RE0LD_---1RB_0LF0RG_1RA0LC_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1606_17 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LE1LD_1RE1LC_1RG0LF_---0LD_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RE1RD_1LE1RC_1LG0RF_---0RD_1LB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1606_18 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LE1LD_1RE1LC_1RG0LF_---0LD_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RE1RD_1LE1RC_1LG0RF_---0RD_1LB1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1606_19 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LF0LD_0LE1RG_0LB1LD_1RA0RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RF0RD_0RE1LG_0RB1RD_1LA0LF_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1606_20 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LF0LD_1LA0LG_0RB0LE_1RB0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RF0RD_1RA0RG_0LB0RE_1LB0RE_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1606_21 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LF0LD_1LA0LG_0RB0LE_1RB1RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RF0RD_1RA0RG_0LB0RE_1LB1LD_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1606_22 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LF0LD_1LA0LG_0RB0LE_1RB1RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RF0RD_1RA0RG_0LB0RE_1LB1LD_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1606_23 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LF0LD_1LA0LG_0RB0LF_1RB0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RF0RD_1RA0RG_0LB0RF_1LB0RE_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1606_24 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LF0LD_1LA0LG_0RB0LF_1RB0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RF0RD_1RA0RG_0LB0RF_1LB0RE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
