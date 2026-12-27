(* CTL7D_3753.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3753) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3753_00 : ~halts (TM_from_str "1RB1LC_0RC1LD_1LA0LA_---1RE_1LA1RF_0LD1RG_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RD_1RA0RA_---1LE_1RA1LF_0RD1LG_0LD1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3753_01 : ~halts (TM_from_str "1RB1LC_0RC1RF_1LD0RD_1RE0LG_---0RF_1RC1LA_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LF_1RD0LD_1LE0RG_---0LF_1LC1RA_1LC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3753_02 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LA0LA_---1RE_1RF0LB_1RB0RG_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RD_1RA0RA_---1LE_1LF0RB_1LB0LG_1LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3753_03 : ~halts (TM_from_str "1RB1LC_1LA0LE_1RD0LA_0RF1RB_---1RD_1LC1RG_1RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RE_1LD0RA_0LF1LB_---1LD_1RC1LG_1LE1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3753_04 : ~halts (TM_from_str "1RB1LC_1LA0LF_0LD0LB_0RE1LE_1RB0LG_1LA1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RF_0RD0RB_0LE1RE_1LB0RG_1RA1LD_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3753_05 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RB0LG_1RE1LC_1RF1RB_1RC---_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1LB0RG_1LE1RC_1LF1LB_1LC---_0RE0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3753_06 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LA_1LA1RB_0RF1RD_0LG0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RA_1RA1LB_0LF1LD_0RG0LG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3753_07 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LA_1RF1RB_1LC1RD_---1RG_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RA_1LF1LB_1RC1LD_---1LG_0LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3753_08 : ~halts (TM_from_str "1RB1LC_1LA1RB_1LD1LF_1RE0LD_1RE0RB_0LA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1RD1RF_1LE0RD_1LE0LB_0RA0RG_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3753_09 : ~halts (TM_from_str "1RB1LC_1LA1RB_1RD0LA_---0LE_0RG1RF_0RG0RC_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1LD0RA_---0RE_0LG1LF_0LG0LC_1RA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3753_10 : ~halts (TM_from_str "1RB1LC_1LA1RB_1RD1LE_0RB1RD_---1LF_0LG0RG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1LD1RE_0LB1LD_---1RF_0RG0LG_0RA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3753_11 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LC_1RE0LA_0LF1RB_1RG0RF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RC_1LE0RA_0RF1LB_1LG0LF_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3753_12 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LE_0RF0RE_1RG1LA_1RE0RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RE_0LF0LE_1LG1RA_1LE0LC_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3753_13 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LG_0RF1RE_---0LF_1RG0RC_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RG_0LF1LE_---0RF_1LG0LC_1RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3753_14 : ~halts (TM_from_str "1RB1LC_1LA1RF_0RD0LC_1LB0RE_---1LA_1RG1LD_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LF_0LD0RC_1RB0LE_---1RA_1LG1RD_1LC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3753_15 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD1LE_1LE0RA_0LF0LA_1RG---_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_1RD1RE_1RE0LA_0RF0RA_1LG---_0RD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3753_16 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LF0RB_1RE1LG_1LA1RA_0RE---_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RF0LB_1LE1RG_1RA1LA_0LE---_1LD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3753_17 : ~halts (TM_from_str "1RB1LC_1LC1LG_---0LD_1RE0LE_0RF1LC_1LA1RE_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RG_---0RD_1LE0RE_0LF1RC_1RA1LE_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3753_18 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LG1LA_0RF0RE_0LF1RA_0RB---_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_0RG1RA_0LF0LE_0RF1LA_0LB---_1LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3753_19 : ~halts (TM_from_str "1RB1LC_1LC1RF_0LE0LD_0LC1LD_0RF---_1RA0LG_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LF_0RE0RD_0RC1RD_0LF---_1LA0RG_1LE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3753_20 : ~halts (TM_from_str "1RB1LC_1LC1RF_1LD0LD_0LE0LC_1RE0RB_0RB1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LF_1RD0RD_0RE0RC_1LE0LB_0LB1LG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3753_21 : ~halts (TM_from_str "1RB1LC_1LC1RG_1LD0LB_1RE1LG_---0RF_0RA0RC_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LG_1RD0RB_1LE1RG_---0LF_0LA0LC_1RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3753_22 : ~halts (TM_from_str "1RB1LC_1RC---_1RD1RE_1LA1RG_1LF0LE_1RC0LC_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1LD1LE_1RA1LG_1RF0RE_1LC0RC_1LC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3753_23 : ~halts (TM_from_str "1RB1LC_1RC0LF_0LD1LA_0RE1LD_0RG1RA_1RD1LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RF_0RD1RA_0LE1RD_0LG1LA_1LD1RB_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3753_24 : ~halts (TM_from_str "1RB1LC_1RC0RG_0LD---_1LF0LE_1LD0RF_1RE0RA_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_0RD---_1RF0RE_1RD0LF_1LE0LA_1RE1LF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
