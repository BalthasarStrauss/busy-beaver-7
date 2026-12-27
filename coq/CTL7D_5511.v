(* CTL7D_5511.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5511) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5511_00 : ~halts (TM_from_str "1RB1LD_1LC0RE_0LF0LD_1LA1LG_1RF1RE_---0RA_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_0RF0RD_1RA1RG_1LF1LE_---0LA_1LB1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5511_01 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LE1LA_1LG0LC_1RF0LF_0RF0RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_0RE1RA_1RG0RC_1LF0RF_0LF0LB_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5511_02 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1RF0LC_1LF0RG_0LA0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_1LF0RC_1RF0LG_0RA0LG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5511_03 : ~halts (TM_from_str "1RB1LD_1LC1RD_1LA0LB_1LE0RB_0RF0LD_---1RG_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_1RA0RB_1RE0LB_0LF0RD_---1LG_1RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5511_04 : ~halts (TM_from_str "1RB1LD_1RC---_1LA0RE_1LG1LE_0RF1RC_0LD0RC_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RA0LE_1RG1RE_0LF1LC_0RD0LC_0RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5511_05 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LD1RB_0RB0LA_0RB1LF_---1LG_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1RD1LB_0LB0RA_0LB1RF_---1RG_0LB1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5511_06 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD0RF_1LA0LB_1LF0RA_1LG0LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD0LF_1RA0RB_1RF0LA_1RG0RB_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5511_07 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA1RB_---1LE_1LB0LG_0RB1LG_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RA1LB_---1RE_1RB0RG_0LB1RG_0LC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5511_08 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA1RE_0RE0LA_0RC1RC_1RD1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RA1LE_0LE0RA_0LC1LC_1LD1RG_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5511_09 : ~halts (TM_from_str "1RB1LD_1RC0RC_1LA1RC_0RB1LE_0LF0LA_1LG0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_1RA1LC_0LB1RE_0RF0RA_1RG0RD_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5511_10 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LA0RB_---0LE_0LF1LE_1RG0RC_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1RA0LB_---0RE_0RF1RE_1LG0LC_1RG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5511_11 : ~halts (TM_from_str "1RB1LD_1RC1RA_1LA0RB_---0LE_1LF1LE_0RC0LG_0RG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1RA0LB_---0RE_1RF1RE_0LC0RG_0LG1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5511_12 : ~halts (TM_from_str "1RB1LD_1RC1RA_1RD0LC_0RE0LA_1LF0RG_0LD1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_1LD0RC_0LE0RA_1RF0LG_0RD1LA_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5511_13 : ~halts (TM_from_str "1RB1LE_0LC0LA_1LE1RD_1RC1RG_0RD0LF_0LF0LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RA_1RE1LD_1LC1LG_0LD0RF_0RF0RB_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5511_14 : ~halts (TM_from_str "1RB1LE_0LC1RG_1LD1RD_1LA0RC_1LF0RB_0RG0LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1LG_1RD1LD_1RA0LC_1RF0LB_0LG0RD_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5511_15 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RA_0LA0LC_1RF0LG_1LE1RE_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LA_0RA0RC_1LF0RG_1RE1LE_1LC0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5511_16 : ~halts (TM_from_str "1RB1LE_0RC0RE_1LD1LB_0LD1RA_1LE0RF_---0RG_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LE_1RD1RB_0RD1LA_1RE0LF_---0LG_0LB1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5511_17 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD0RB_1LA---_0LE1RA_1LB0RG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1LD0LB_1RA---_0RE1LA_1RB0LG_1RG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5511_18 : ~halts (TM_from_str "1RB1LE_0RC0RG_0RD0RB_1RE---_1LF1LF_0LF1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_0LD0LB_1LE---_1RF1RF_0RF1LA_1RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5511_19 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD0RB_1RE---_1LA0LF_0LF1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD0LB_1LE---_1RA0RF_0RF1LA_1RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5511_20 : ~halts (TM_from_str "1RB1LE_0RC1LA_1RD0RE_1LE---_1RG1RF_1LB0LF_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RA_1LD0LE_1RE---_1LG1LF_1RB0RF_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5511_21 : ~halts (TM_from_str "1RB1LE_0RC1LC_0LD0RD_1LA1RD_0LF1LG_0RD---_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RC_0RD0LD_1RA1LD_0RF1RG_0LD---_0RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5511_22 : ~halts (TM_from_str "1RB1LE_0RC1RA_1LD1LG_1LB0LF_---0RD_1LG0LE_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LA_1RD1RG_1RB0RF_---0LD_1RG0RE_0LB1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5511_23 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0RB_1LA1LG_1LC0LF_1LC0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0LB_1RA1RG_1RC0RF_1RC0RA_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5511_24 : ~halts (TM_from_str "1RB1LE_1LC0LB_1RF0LD_0RE1LA_0RF---_1LB0RG_1RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RB_1LF0RD_0LE1RA_0LF---_1RB0LG_1LC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
