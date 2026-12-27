(* CTL7D_5567.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5567) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5567_00 : ~halts (TM_from_str "1RB0RF_1LC0LE_0RF0LD_1LE1LG_0LB1RC_1RA0RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_0LF0RD_1RE1RG_0RB1LC_1LA0LF_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5567_01 : ~halts (TM_from_str "1RB0RF_1LC0LF_0RA1LD_1LE1RF_1LB0LG_0RG0RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_0LA1RD_1RE1LF_1RB0RG_0LG0LD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5567_02 : ~halts (TM_from_str "1RB0RF_1LC1LD_1LE1LA_1RE0LB_0RA0RG_---1RE_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RD_1RE1RA_1LE0RB_0LA0LG_---1LE_1RB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5567_03 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_0RC1LG_1LF---_1LA0RA_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE0RD_0LC1RG_1RF---_1RA0LA_0RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5567_04 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_1LB1LG_1LF---_1LA0RA_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE0RD_1RB1RG_1RF---_1RA0LA_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5567_05 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LC1RB_0RB0RE_1LE0RA_0RG0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_0RC1LB_0LB0LE_1RE0LA_0LG0RF_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5567_06 : ~halts (TM_from_str "1RB0RF_1LC1RD_0LC1RB_0RB0RE_1LE0RA_0RG0RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_0RC1LB_0LB0LE_1RE0LA_0LG0LD_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5567_07 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RD1LB_1LA1LD_---1RA_0RA1RG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1LD1RB_1RA1RD_---1LA_0LA1LG_1RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5567_08 : ~halts (TM_from_str "1RB0RF_1RC0LF_1LD0RA_0RB0LE_0RD1LB_0LA1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_1RD0LA_0LB0RE_0LD1RB_0RA1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5567_09 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LB0RE_0RF1LC_1RG0LC_---1RE_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RD_1RB0LE_0LF1RC_1LG0RC_---1LE_1LA1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5567_10 : ~halts (TM_from_str "1RB0RF_1RC1RD_1LD1LC_1LE1RB_1RF0LE_0LG1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LD_1RD1RC_1RE1LB_1LF0RE_0RG1LA_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5567_11 : ~halts (TM_from_str "1RB0RG_0LC0RG_0RE0LD_0RC1LF_0LF1RA_1LC1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LG_0LE0RD_0LC1RF_0RF1LA_1RC1RB_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5567_12 : ~halts (TM_from_str "1RB0RG_0LC1RE_1RE1LD_0RB1LB_1RF0LC_1RA0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LE_1LE1RD_0LB1RB_1LF0RC_1LA0RD_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5567_13 : ~halts (TM_from_str "1RB0RG_0RC---_0RD0RF_1LE1LF_0LE1RA_1LC0RA_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_0LD0LF_1RE1RF_0RE1LA_1RC0LA_0LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5567_14 : ~halts (TM_from_str "1RB0RG_0RC0LB_1LD1LC_0RE1LA_1RA1RF_1LC1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RB_1RD1RC_0LE1RA_1LA1LF_1RC1RA_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5567_15 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LC0LD_1RA1LD_0RB1LF_1LE1LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1RC0RD_1LA1RD_0LB1RF_1RE1RE_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5567_16 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD0LE_0LD1RA_1LE0RF_0RB1RC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_1RD0RE_0RD1LA_1RE0LF_0LB1LC_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5567_17 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD---_0LE0LG_0LD1RA_0RB1RG_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD---_0RE0RG_0RD1LA_0LB1LG_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5567_18 : ~halts (TM_from_str "1RB0RG_0RC0RG_1RD---_1LE0RB_1LE1LF_0LF1RA_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LG_1LD---_1RE0LB_1RE1RF_0RF1LA_0LB0LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5567_19 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LB1RC_0LE0LF_---0RB_0LA1LA_0RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_1RB1LC_0RE0RF_---0LB_0RA1RA_0LG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5567_20 : ~halts (TM_from_str "1RB0RG_1LC---_0LC1RD_1RE0LC_0RB0RF_1LF0RA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0RC1LD_1LE0RC_0LB0LF_1RF0LA_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5567_21 : ~halts (TM_from_str "1RB0RG_1LC0RA_1LE0LD_0LB0LA_0RF---_1RD0RF_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1RE0RD_0RB0RA_0LF---_1LD0LF_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5567_22 : ~halts (TM_from_str "1RB0RG_1LC0RB_1LE1LD_1RB0LG_0LC1LF_1RA0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LB_1RE1RD_1LB0RG_0RC1RF_1LA0LG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5567_23 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LE0LD_1LC1LG_1RF0LF_0LD---_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RE0RD_1RC1RG_1LF0RF_0RD---_0LB0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5567_24 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LE1LD_0RE0RE_1LF0LC_1LG---_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RE1RD_0LE0LE_1RF0RC_1RG---_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
