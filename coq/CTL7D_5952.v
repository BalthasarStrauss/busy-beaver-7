(* CTL7D_5952.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5952) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5952_00 : ~halts (TM_from_str "1RB0RB_0RC1LD_1LB1RC_1LA0LE_0LA1LF_0LG1LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RD_1RB1LC_1RA0RE_0RA1RF_0RG1RB_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5952_01 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LB_1LE1RC_0RA1LC_1LG1LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1LD0RB_1RE1LC_0LA1RC_1RG1RE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5952_02 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RC_0LA1LE_0LF0LB_0RA---_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RG_1RD1LC_0RA1RE_0RF0RB_0LA---_1LC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5952_03 : ~halts (TM_from_str "1RB0RB_0RC1LG_1LD1RC_0LA1LE_0LF0LB_0RB---_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RG_1RD1LC_0RA1RE_0RF0RB_0LB---_1RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5952_04 : ~halts (TM_from_str "1RB0RB_1LC0RA_1LG0LD_1LE0LD_1LF1LG_1LA1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_1RG0RD_1RE0RD_1RF1RG_1RA1RE_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5952_05 : ~halts (TM_from_str "1RB0RB_1LC0RF_1LE0LD_0LC0LG_1RB0RE_1RA---_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_1RE0RD_0RC0RG_1LB0LE_1LA---_1RG0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5952_06 : ~halts (TM_from_str "1RB0RB_1LC0RG_0LD0RD_1LE1RD_---1LF_1LA0LG_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_0RD0LD_1RE1LD_---1RF_1RA0RG_1RF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5952_07 : ~halts (TM_from_str "1RB0RB_1LC1RD_0LE0LD_0RB1RB_0RF1LG_0RD---_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_0RE0RD_0LB1LB_0LF1RG_0LD---_1RE0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5952_08 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LF0LD_1LA---_0RB1LA_0LC0LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RF0RD_1RA---_0LB1RA_0RC0RG_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5952_09 : ~halts (TM_from_str "1RB0RB_1RC0RB_0RD0RF_0LE0LG_1LF0LE_1LA0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LB_0LD0LF_0RE0RG_1RF0RE_1RA0RD_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5952_10 : ~halts (TM_from_str "1RB0RB_1RC1RA_1LD1RD_0LF0LE_0RA1LC_0RE1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LA_1RD1LD_0RF0RE_0LA1RC_0LE1RG_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5952_11 : ~halts (TM_from_str "1RB0RC_0LA0RF_1LD0LG_1LE---_0RB1LG_1LD1RA_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA0LF_1RD0RG_1RE---_0LB1RG_1RD1LA_1RB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5952_12 : ~halts (TM_from_str "1RB0RC_0LC1LB_1RE0LD_0RE1LF_1RA---_0RA0LG_0LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RB_1LE0RD_0LE1RF_1LA---_0LA0RG_0RF1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5952_13 : ~halts (TM_from_str "1RB0RC_0RC---_1RD1LG_1LE0RD_1LF1LC_0LE0LA_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC---_1LD1RG_1RE0LD_1RF1RC_0RE0RA_0LG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5952_14 : ~halts (TM_from_str "1RB0RC_0RC0LE_1RD1RG_1LE0RA_1RA1LF_0LD0RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RE_1LD1LG_1RE0LA_1LA1RF_0RD0LB_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5952_15 : ~halts (TM_from_str "1RB0RC_0RC0RA_0RD0RB_0RE0RG_1LF---_0LF1RA_1LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LA_0LD0LB_0LE0LG_1RF---_0RF1LA_1RG1RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5952_16 : ~halts (TM_from_str "1RB0RC_1LA1RD_1LE0RD_0LC1RB_1LF0RA_1LG0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LD_1RE0LD_0RC1LB_1RF0LA_1RG0RF_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5952_17 : ~halts (TM_from_str "1RB0RC_1LB0RC_---0RD_1LE1RD_1LF1LG_0RD0LC_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB0LC_---0LD_1RE1LD_1RF1RG_0LD0RC_1RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5952_18 : ~halts (TM_from_str "1RB0RC_1LC---_1RD1LC_1RE0RE_1RF0LD_1RA0LG_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC---_1LD1RC_1LE0LE_1LF0RD_1LA0RG_1LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5952_19 : ~halts (TM_from_str "1RB0RC_1RC---_0RD1LG_1RE1RB_1LF1RC_0RA0LG_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_0LD1RG_1LE1LB_1RF1LC_0LA0RG_0RF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5952_20 : ~halts (TM_from_str "1RB0RC_1RC0LD_1LD0RF_1RG0LE_0RG1LF_0LA0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RD_1RD0LF_1LG0RE_0LG1RF_0RA0RB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5952_21 : ~halts (TM_from_str "1RB0RD_0LC0LA_1LF0LD_1LE0RG_1LB---_1RG0RA_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RA_1RF0RD_1RE0LG_1RB---_1LG0LA_1RC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5952_22 : ~halts (TM_from_str "1RB0RD_0LC0LF_0LG1LD_1RA0LE_1LB1RA_0LD0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RF_0RG1RD_1LA0RE_1RB1LA_0RD0LA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5952_23 : ~halts (TM_from_str "1RB0RD_0LC1RA_---1LD_0LE1LF_1LA1LG_0RC1LC_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LA_---1RD_0RE1RF_1RA1RG_0LC1RC_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5952_24 : ~halts (TM_from_str "1RB0RD_0LC1RA_1LA1LD_0RE1LF_---1LB_0LG1LC_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LA_1RA1RD_0LE1RF_---1RB_0RG1RC_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
