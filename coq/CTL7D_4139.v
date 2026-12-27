(* CTL7D_4139.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4139) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4139_00 : ~halts (TM_from_str "1RB1LC_1LA1RE_0LD0LA_1LB1RF_---0RF_1LA1RG_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0RD0RA_1RB1LF_---0LF_1RA1LG_1RA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4139_01 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD0LA_1RG0LB_0RF0RC_0RA0LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0LD0RA_1LG0RB_0LF0LC_0LA0RF_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4139_02 : ~halts (TM_from_str "1RB1LC_1LA1RE_0RD1LG_---1LB_1LE1RF_0RE1RB_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_0LD1RG_---1RB_1RE1LF_0LE1LB_0RC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4139_03 : ~halts (TM_from_str "1RB1LC_1LC---_0RG0LD_1LE0LA_0LF0RF_1LC0LG_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_0LG0RD_1RE0RA_0RF0LF_1RC0RG_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4139_04 : ~halts (TM_from_str "1RB1LC_1LC---_0RG0LD_1LE0LA_0LF0RF_1LC1RF_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_0LG0RD_1RE0RA_0RF0LF_1RC1LF_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4139_05 : ~halts (TM_from_str "1RB1LC_1LC0RD_1RE1LA_1LE1RA_1RB1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1LE1RA_1RE1LA_1LB1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4139_06 : ~halts (TM_from_str "1RB1LC_1LC0RF_0LF1LD_1LE0LA_1LA1RE_0RG1RB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_0RF1RD_1RE0RA_1RA1LE_0LG1LB_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4139_07 : ~halts (TM_from_str "1RB1LC_1RC0LG_1RD1RE_0LA---_1LA0RF_1LG1RC_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RG_1LD1LE_0RA---_1RA0LF_1RG1LC_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4139_08 : ~halts (TM_from_str "1RB1LC_1RC1RB_1RD1LE_1LA0RF_1LF1LA_0RA0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LB_1LD1RE_1RA0LF_1RF1RA_0LA0RG_0RE---") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4139_09 : ~halts (TM_from_str "1RB1LD_0LB1LC_1RA1LC_---0LE_1RF0LF_0RG1LD_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB1RC_1LA1RC_---0RE_1LF0RF_0LG1RD_0RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4139_10 : ~halts (TM_from_str "1RB1LD_0LC---_0RA0LD_1RE0LG_1RF0RC_1LA0LE_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_0LA0RD_1LE0RG_1LF0LC_1RA0RE_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4139_11 : ~halts (TM_from_str "1RB1LD_0LC0RC_1LA1RC_0LE1LF_0RF---_0LG0LA_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1RA1LC_0RE1RF_0LF---_0RG0RA_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4139_12 : ~halts (TM_from_str "1RB1LD_0LC0RE_1RA1LC_---0LE_1RF0LF_1RG1LD_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LE_1LA1RC_---0RE_1LF0RF_1LG1RD_1RC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4139_13 : ~halts (TM_from_str "1RB1LD_0LC1RE_0RA1RD_1LA0LA_0RG1RF_1RD1RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LE_0LA1LD_1RA0RA_0LG1LF_1LD1LB_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4139_14 : ~halts (TM_from_str "1RB1LD_0RC1RG_1LD0RD_1LE0LA_0RE1LF_1LA0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LG_1RD0LD_1RE0RA_0LE1RF_1RA0RF_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4139_15 : ~halts (TM_from_str "1RB1LD_0RC1RG_1RD0RF_1LE1LE_1RG1LF_1RA0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LG_1LD0LF_1RE1RE_1LG1RF_1LA0RD_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4139_16 : ~halts (TM_from_str "1RB1LD_1LB1LC_0LD0LG_0RE0LA_1RF0RB_1RC0RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB1RC_0RD0RG_0LE0RA_1LF0LB_1LC0LF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4139_17 : ~halts (TM_from_str "1RB1LD_1LC---_0LD1LC_1RE1LE_1RF0LG_1RA0RD_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_0RD1RC_1LE1RE_1LF0RG_1LA0LD_0LE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4139_18 : ~halts (TM_from_str "1RB1LD_1LC---_1LA1RC_1LE0LA_1RF0LE_0RG0RC_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_1RA1LC_1RE0RA_1LF0RE_0LG0LC_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4139_19 : ~halts (TM_from_str "1RB1LD_1LC---_1RE0LD_1LC0LA_1RG1RF_0RG0RB_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_1LE0RD_1RC0RA_1LG1LF_0LG0LB_1LD1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4139_20 : ~halts (TM_from_str "1RB1LD_1LC---_1RE0LD_1RC0LA_1RG0RF_1RC1RB_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC---_1LE0RD_1LC0RA_1LG0LF_1LC1LB_0RA1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4139_21 : ~halts (TM_from_str "1RB1LD_1LC0LF_---0RD_1RE1LD_1RG1LB_1RE0LE_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RF_---0LD_1LE1RD_1LG1RB_1LE0RE_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4139_22 : ~halts (TM_from_str "1RB1LD_1LC0RE_---0RA_0LE0LG_1LF0LB_1RC0RD_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_---0LA_0RE0RG_1RF0RB_1LC0LD_1RD0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4139_23 : ~halts (TM_from_str "1RB1LD_1LC0RE_1LA1RC_1LC0LA_---0RF_1LG0RC_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1RA1LC_1RC0RA_---0LF_1RG0LC_1RF1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4139_24 : ~halts (TM_from_str "1RB1LD_1LC0RE_1RA0LD_1RA1LG_0LF0RC_1LC---_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_1LA0RD_1LA1RG_0RF0LC_1RC---_1RA1RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
