(* CTL7D_1545.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1545) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1545_00 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD1LB_1LE1LE_0LA0LD_0RG1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LF_1RD1RB_1RE1RE_0RA0RD_0LG1LA_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1545_01 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RF_1RE0LE_1LB0LD_1RA0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD0LF_1LE0RE_1RB0RD_1LA0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1545_02 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD1RF_1RA0LE_1RB0LD_0LF0RD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LG_1RD1LF_1LA0RE_1LB0RD_0RF0LD_1RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1545_03 : ~halts (TM_from_str "1RB1RD_0LC---_0RA1RD_1LE1RC_0LG1LF_0RD0LF_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC---_0LA1LD_1RE1LC_0RG1RF_0LD0RF_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1545_04 : ~halts (TM_from_str "1RB1RD_0LC---_1LD1LC_0RE1RF_0RA1RE_1RA0LG_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC---_1RD1RC_0LE1LF_0LA1LE_1LA0RG_0RC1RG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1545_05 : ~halts (TM_from_str "1RB1RD_0LC---_1RD0RC_1LE0RA_0LF1LD_0LG0RD_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC---_1LD0LC_1RE0LA_0RF1RD_0RG0LD_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1545_06 : ~halts (TM_from_str "1RB1RD_0LC0LA_1RA1LB_0RE1LD_0LF0RF_1LF1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0RA_1LA1RB_0LE1RD_0RF0LF_1RF1LG_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1545_07 : ~halts (TM_from_str "1RB1RD_0LC0LB_0LE1LD_1LB0RF_1RE1RF_0RA1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0RB_0RE1RD_1RB0LF_1LE1LF_0LA1LG_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1545_08 : ~halts (TM_from_str "1RB1RD_0LC0LB_1RE0RD_0RE1RG_1LF1RA_1LA0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0RB_1LE0LD_0LE1LG_1RF1LA_1RA0LA_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1545_09 : ~halts (TM_from_str "1RB1RD_0LC0LC_1LE0LD_1LC0RF_0RA0LC_1RG---_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0RC_1RE0RD_1RC0LF_0LA0RC_1LG---_0LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1545_10 : ~halts (TM_from_str "1RB1RD_0LC0LD_1LG0RD_1RE0RC_1LF0RA_1LB0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0RD_1RG0LD_1LE0LC_1RF0LA_1RB0RF_1LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1545_11 : ~halts (TM_from_str "1RB1RD_0LC0LE_1LD1LC_1LE1RD_0RF1LG_0RA1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0RE_1RD1RC_1RE1LD_0LF1RG_0LA1LF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1545_12 : ~halts (TM_from_str "1RB1RD_0LC0LF_1RC0RD_1RE1RG_1LB1LF_0RD0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0RF_1LC0LD_1LE1LG_1RB1RF_0LD0RB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1545_13 : ~halts (TM_from_str "1RB1RD_0LC0LF_1RC0RD_1RE1RG_1LB1LF_1RB0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0RF_1LC0LD_1LE1LG_1RB1RF_1LB0RB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1545_14 : ~halts (TM_from_str "1RB1RD_0LC0LF_1RC0RD_1RE1RG_1LF1LB_1RE0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0RF_1LC0LD_1LE1LG_1RF1RB_1LE0RB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1545_15 : ~halts (TM_from_str "1RB1RD_0LC0RA_---0LD_1RE0RG_1LF1LG_1RB0LE_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_---0RD_1LE0LG_1RF1RG_1LB0RE_1RE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1545_16 : ~halts (TM_from_str "1RB1RD_0LC0RA_---1LD_1RA1LE_0LG0LF_1LD0LD_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_---1RD_1LA1RE_0RG0RF_1RD0RD_0RA1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1545_17 : ~halts (TM_from_str "1RB1RD_0LC0RA_---1LD_1RA1LE_0LG0LF_1RB0LD_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_---1RD_1LA1RE_0RG0RF_1LB0RD_0RA1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1545_18 : ~halts (TM_from_str "1RB1RD_0LC0RA_0LE0RD_1LE0LB_0LF0LD_1LA0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_0RE0LD_1RE0RB_0RF0RD_1RA0RG_0RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1545_19 : ~halts (TM_from_str "1RB1RD_0LC0RA_0LE0RD_1LE0LB_0LF0LD_1LA0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_0RE0LD_1RE0RB_0RF0RD_1RA0RG_1RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1545_20 : ~halts (TM_from_str "1RB1RD_0LC0RA_0LE0RD_1LE0LB_0LF0LD_1LA1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_0RE0LD_1RE0RB_0RF0RD_1RA1RG_0LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1545_21 : ~halts (TM_from_str "1RB1RD_0LC0RA_0RD0RB_1LE0LB_0LF0LD_1LA0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_0LD0LB_1RE0RB_0RF0RD_1RA0RG_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1545_22 : ~halts (TM_from_str "1RB1RD_0LC0RA_0RD0RB_1LE0LB_0LF0LD_1LA0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_0LD0LB_1RE0RB_0RF0RD_1RA0RG_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1545_23 : ~halts (TM_from_str "1RB1RD_0LC0RA_0RD0RB_1LE0LB_0LF0LD_1LA1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_0LD0LB_1RE0RB_0RF0RD_1RA1RG_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1545_24 : ~halts (TM_from_str "1RB1RD_0LC0RA_0RD0RD_1LE0LB_0LF0LD_1LA0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LA_0LD0LD_1RE0RB_0RF0RD_1RA0RG_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
