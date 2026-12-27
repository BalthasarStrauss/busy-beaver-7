(* CTL7D_3567.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3567) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3567_00 : ~halts (TM_from_str "1RB0LC_0RC1RC_1LD1RB_1LA0LE_1LG1LF_0RA1RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LC_1RD1LB_1RA0RE_1RG1RF_0LA1LD_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3567_01 : ~halts (TM_from_str "1RB0LC_0RC1RD_0RD0LE_1LE1RA_1RF0LF_1RG1LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_0LD0RE_1RE1LA_1LF0RF_1LG1RE_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3567_02 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LA0LE_0RE0RG_1RC0LF_1RB1LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_1RA0RE_0LE0LG_1LC0RF_1LB1RE_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3567_03 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LC_1LE0LD_1RF1RA_---1RG_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD1RC_1RE0RD_1LF1LA_---1LG_0LD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3567_04 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD1LD_1LA1LD_0LG1RF_0RE1RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1LD1RD_1RA1RD_0RG1LF_0LE1LB_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3567_05 : ~halts (TM_from_str "1RB0LC_0RC1RG_0LD0LF_1RE---_1LC1RB_1RD1LA_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LG_0RD0RF_1LE---_1RC1LB_1LD1RA_1RE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3567_06 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD0LE_0LA0LA_0LF0LE_0RA1LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LG_1RD0RE_0RA0RA_0RF0RE_0LA1RE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3567_07 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LD_0RE1LA_1LF1RD_1LG0LA_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RD_0LE1RA_1RF1LD_1RG0RA_0LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3567_08 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LD_0RE1LA_1LF1RD_1LG1LE_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RD_0LE1RA_1RF1LD_1RG1RE_1LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3567_09 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LD_0RE1LA_1LF1RD_1RG1LA_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RD_0LE1RA_1RF1LD_1LG1RA_1LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3567_10 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LG_1LE1RG_0LF1RF_1RB0RD_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RG_1RE1LG_0RF1LF_1LB0LD_0LD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3567_11 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LA1RG_1LD1LE_1LF---_0RC0LG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_1RA1LG_1RD1RE_1RF---_0LC0RG_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3567_12 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LB0LA_1RF1LE_1RD1LD_0RG0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_1RB0RA_1LF1RE_1LD1RD_0LG0LE_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3567_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RF_1LB0LF_0RD0RF_0RA0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD0LF_1RB0RF_0LD0LF_0LA0RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3567_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RD0LA_1RB1RG_1RF1LA_0RC1RD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1LD0RA_1LB1LG_1LF1RA_0LC1LD_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3567_15 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LA0RB_1LB1LE_1RF0RD_---0RG_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_1RA0LB_1RB1RE_1LF0LD_---0LG_1LC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3567_16 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB0LF_0RG0RE_1RC1RD_---1RE_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB0RF_0LG0LE_1LC1LD_---1LE_1RC0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3567_17 : ~halts (TM_from_str "1RB0LC_1LA1LE_0RD0LA_1LB1RG_1RC1RF_0RB1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RE_0LD0RA_1RB1LG_1LC1LF_0LB1RD_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3567_18 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA0LA_0LD1RE_0RF---_1RG1RB_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1LA0RA_0RD1LE_0LF---_1LG1LB_1LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3567_19 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA0LA_0RE0RG_1RF1RB_0LF1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1LA0RA_0LE0LG_1LF1LB_0RF1LA_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3567_20 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LA_1LB---_0RG0LF_0LC0RA_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RA_1RB---_0LG0RF_0RC0LA_1LC0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3567_21 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LA_1LB---_0RG0LF_1LB0RA_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RA_1RB---_0LG0RF_1RB0LA_1LC0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3567_22 : ~halts (TM_from_str "1RB0LC_1LC0LF_1RD0LB_0RE0RC_1RA0RG_1LB0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RF_1LD0RB_0LE0LC_1LA0LG_1RB0LA_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3567_23 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA0LD_1LC1RG_1RD0RF_1RC---_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RA0RD_1RC1LG_1LD0LF_1LC---_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3567_24 : ~halts (TM_from_str "1RB0LC_1LC1RA_1RD1LB_0RF0RE_---0LF_1RD1RG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_1LD1RB_0LF0LE_---0RF_1LD1LG_0LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
