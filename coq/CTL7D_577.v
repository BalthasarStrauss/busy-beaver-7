(* CTL7D_577.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 577) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_577_00 : ~halts (TM_from_str "1RB0RC_1LC1RG_1RG1LD_0RE0LF_---0RF_0LC1LF_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1LG1RD_0LE0RF_---0LF_0RC1RF_1LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_577_01 : ~halts (TM_from_str "1RB0RC_1RC---_1LD0RF_0RD1LE_0LG1LF_0LE1LG_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD0LF_0LD1RE_0RG1RF_0RE1RG_1LA1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_577_02 : ~halts (TM_from_str "1RB0RC_1RC---_1LD0RF_1LD1LE_0LG1LF_0LE1LG_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD0LF_1RD1RE_0RG1RF_0RE1RG_1LA1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_577_03 : ~halts (TM_from_str "1RB0RC_1RC---_1LD0RF_1LE0LA_0LA0RG_1RE0RD_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD0LF_1RE0RA_0RA0LG_1LE0LD_1LA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_577_04 : ~halts (TM_from_str "1RB0RC_1RC---_1LD0RF_1LF0LE_0RF1LD_0LA0RG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD0LF_1RF0RE_0LF1RD_0RA0LG_1LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_577_05 : ~halts (TM_from_str "1RB0RC_1RC---_1LD0RF_1LF0LE_1RB1LD_0LA0RG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD0LF_1RF0RE_1LB1RD_0RA0LG_1LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_577_06 : ~halts (TM_from_str "1RB0RC_1RC---_1LD1RA_1LE0LD_0LF0LE_0RG1RA_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD1LA_1RE0RD_0RF0RE_0LG1LA_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_577_07 : ~halts (TM_from_str "1RB0RC_1RC---_1LD1RA_1RD1LE_1LF1LE_0LA0LG_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD1LA_1LD1RE_1RF1RE_0RA0RG_1LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_577_08 : ~halts (TM_from_str "1RB0RC_1RC---_1LD1RF_1RF1LE_1LC0LD_1RG0RA_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD1LF_1LF1RE_1RC0RD_1LG0LA_1LF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_577_09 : ~halts (TM_from_str "1RB0RC_1RC---_1LD1RG_0LE0LE_1RF1LE_0LC0LF_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD1LG_0RE0RE_1LF1RE_0RC0RF_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_577_10 : ~halts (TM_from_str "1RB0RC_1RC---_1LD1RG_1RF0LE_1RB0LD_1LC1RG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD1LG_1LF0RE_1LB0RD_1RC1LG_1LA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_577_11 : ~halts (TM_from_str "1RB0RC_1RC---_1RD1RC_1RE0LG_0RF0LE_1RG1RA_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1LD1LC_1LE0RG_0LF0RE_1LG1LA_1RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_577_12 : ~halts (TM_from_str "1RB0RC_1RC---_1RD1RG_1LE0LF_1RC0LD_0LD0RB_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1LD1LG_1RE0RF_1LC0RD_0RD0LB_1LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_577_13 : ~halts (TM_from_str "1RB0RC_1RC---_1RD1RG_1LE0LF_1RC0LD_0LD0RE_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1LD1LG_1RE0RF_1LC0RD_0RD0LE_1LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_577_14 : ~halts (TM_from_str "1RB0RC_1RC---_1RD1RG_1LE1LA_1LF0LF_1RG0LE_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1LD1LG_1RE1RA_1RF0RF_1LG0RE_1LB0RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_577_15 : ~halts (TM_from_str "1RB0RC_1RC0LA_1LD0RE_0LB0LA_0RF0RD_1LA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RA_1RD0LE_0RB0RA_0LF0LD_1RA1LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_577_16 : ~halts (TM_from_str "1RB0RC_1RC0LA_1LD0RE_0LB0LA_0RF0RD_1LD1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RA_1RD0LE_0RB0RA_0LF0LD_1RD1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_577_17 : ~halts (TM_from_str "1RB0RC_1RC0LA_1LD0RE_0LB0LA_1RF0RD_0LA0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RA_1RD0LE_0RB0RA_1LF0LD_0RA0LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_577_18 : ~halts (TM_from_str "1RB0RC_1RC0LA_1LD0RE_0LB0LA_1RF0RD_1RD0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RA_1RD0LE_0RB0RA_1LF0LD_1LD0LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_577_19 : ~halts (TM_from_str "1RB0RC_1RC0LA_1RD0LF_1RE0RG_1LF1RA_1LC0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RA_1LD0RF_1LE0LG_1RF1LA_1RC0RC_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_577_20 : ~halts (TM_from_str "1RB0RC_1RC0LB_0LD0RE_1LC1LB_1LF1RG_1RA1RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RB_0RD0LE_1RC1RB_1RF1LG_1LA1LD_1LF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_577_21 : ~halts (TM_from_str "1RB0RC_1RC0LC_1RD0LB_1LC1RE_0RF---_1RG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RC_1LD0RB_1RC1LE_0LF---_1LG0RC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_577_22 : ~halts (TM_from_str "1RB0RC_1RC0LC_1RD0LB_1LD1RE_0RF1LC_1RG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RC_1LD0RB_1RD1LE_0LF1RC_1LG0RC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_577_23 : ~halts (TM_from_str "1RB0RC_1RC0LD_0LB0RG_1LG0LE_1RF1LD_1RA---_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RD_0RB0LG_1RG0RE_1LF1RD_1LA---_1LE1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_577_24 : ~halts (TM_from_str "1RB0RC_1RC0LD_0RD0LG_0RE1RA_1LE1RF_---0LC_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RD_0LD0RG_0LE1LA_1RE1LF_---0RC_1RA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
