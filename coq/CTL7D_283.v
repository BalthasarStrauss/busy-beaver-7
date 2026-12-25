(* CTL7D_283.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 283) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_00 : ~halts (TM_from_str "1RB0LD_1LB1RC_1RF0LD_1RG1LE_1LC1LE_---0RG_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB1LC_1LF0RD_1LG1RE_1RC1RE_---0LG_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_01 : ~halts (TM_from_str "1RB0LD_1LC---_0LE1LD_1LC0RA_0RF0LC_1RG0RG_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_0RE1RD_1RC0LA_0LF0RC_1LG0LG_0LD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_02 : ~halts (TM_from_str "1RB0LD_1LC---_0LG1RD_1RE1LD_0RA1RF_1LA0RC_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_0RG1LD_1LE1RD_0LA1LF_1RA0LC_0RG0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_03 : ~halts (TM_from_str "1RB0LD_1LC---_0LG1RD_1RE1LD_0RA1RF_1LA0RC_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_0RG1LD_1LE1RD_0LA1LF_1RA0LC_0RG1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_04 : ~halts (TM_from_str "1RB0LD_1LC---_1LD0LB_1LE0LC_0RF0RG_0RG1RE_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_1RD0RB_1RE0RC_0LF0LG_0LG1LE_0LA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_05 : ~halts (TM_from_str "1RB0LD_1LC---_1RE1LD_1LC0LC_0RG1RF_0RA0RD_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_1LE1RD_1RC0RC_0LG1LF_0LA0LD_0RA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_06 : ~halts (TM_from_str "1RB0LD_1LC---_1RE1LD_1LC0LC_0RG1RF_0RA0RD_1LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_1LE1RD_1RC0RC_0LG1LF_0LA0LD_1RG1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_07 : ~halts (TM_from_str "1RB0LD_1LC0LA_1LA1LD_1RE0RB_1RB1RF_0RG0RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RA_1RA1RD_1LE0LB_1LB1LF_0LG0LD_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_08 : ~halts (TM_from_str "1RB0LD_1LC0LA_1RF1RD_0RF0LE_1LE1LB_1RG0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RA_1LF1LD_0LF0RE_1RE1RB_1LG0LC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_09 : ~halts (TM_from_str "1RB0LD_1LC0LB_0RD0LC_0LE0RF_1LB---_0RA1RG_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RB_0LD0RC_0RE0LF_1RB---_0LA1LG_0LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_10 : ~halts (TM_from_str "1RB0LD_1LC0LB_1RD1LC_1RE1LA_0RF---_0RG1RG_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RB_1LD1RC_1LE1RA_0LF---_0LG1LG_1RG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_11 : ~halts (TM_from_str "1RB0LD_1LC0LC_0RA1LB_1RE0RD_1RF1RA_0RG0RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RC_0LA1RB_1LE0LD_1LF1LA_0LG0LB_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_12 : ~halts (TM_from_str "1RB0LD_1LC0LC_0RA1LB_1RE0RD_1RF1RA_1RG0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RC_0LA1RB_1LE0LD_1LF1LA_1LG0LB_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_13 : ~halts (TM_from_str "1RB0LD_1LC0LD_0LA1LD_1RE1LG_1RF1LF_0RB0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RD_0RA1RD_1LE1RG_1LF1RF_0LB0RE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_14 : ~halts (TM_from_str "1RB0LD_1LC0LE_0RF0LD_1LA1RG_1LD1LB_1RB0RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RE_0LF0RD_1RA1LG_1RD1RB_1LB0LD_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_283_15 : ~halts (TM_from_str "1RB0LD_1LC0LE_1LA1LD_0LB---_1RE0RF_1RG0LD_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RE_1RA1RD_0RB---_1LE0LF_1LG0RD_1RC0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_16 : ~halts (TM_from_str "1RB0LD_1LC0LF_0RD0LD_1LE0RF_1LA0LG_1RD1RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RF_0LD0RD_1RE0LF_1RA0RG_1LD1LC_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_283_17 : ~halts (TM_from_str "1RB0LD_1LC0LF_1RE0RD_1LD1LB_1LA0LE_---0RG_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RF_1LE0LD_1RD1RB_1RA0RE_---0LG_1LG0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_18 : ~halts (TM_from_str "1RB0LD_1LC0LG_0RA0LB_0LE0LA_1RE1RF_1RA---_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RG_0LA0RB_0RE0RA_1LE1LF_1LA---_1RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_19 : ~halts (TM_from_str "1RB0LD_1LC0LG_0RE0RD_1RC1RD_0LE1RF_1LB---_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RG_0LE0LD_1LC1LD_0RE1LF_1RB---_0RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_20 : ~halts (TM_from_str "1RB0LD_1LC0LG_0RE0RD_1RC1RD_0LF1RF_1LB---_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RG_0LE0LD_1LC1LD_0RF1LF_1RB---_0RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_21 : ~halts (TM_from_str "1RB0LD_1LC0LG_1RD0LB_1RA0LE_0RC1RF_1RE---_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RG_1LD0RB_1LA0RE_0LC1LF_1LE---_0RB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_22 : ~halts (TM_from_str "1RB0LD_1LC0RA_---0RA_1RE1LD_1RF1LA_1LA0RG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_---0LA_1LE1RD_1LF1RA_1RA0LG_1LC1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_283_23 : ~halts (TM_from_str "1RB0LD_1LC0RA_0LG1RD_1LE1RE_0LC0LF_1LD0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_0RG1LD_1RE1LE_0RC0RF_1RD0LG_1LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_283_24 : ~halts (TM_from_str "1RB0LD_1LC0RA_1LG0LD_1LE1LF_1RA0LB_1RF0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1RG0RD_1RE1RF_1LA0RB_1LF0LE_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
