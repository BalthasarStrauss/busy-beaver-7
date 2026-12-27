(* CTL7D_5643.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5643) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5643_00 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1LA_0RE1RE_1LC1RD_1LG1RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_1RD1RA_0LE1LE_1RC1LD_1RG1LC_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5643_01 : ~halts (TM_from_str "1RB0LB_0RC1LF_1LD1RC_0LE1LA_1RB0RB_1LG1LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RF_1RD1LC_0RE1RA_1LB0LB_1RG1RD_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5643_02 : ~halts (TM_from_str "1RB0LB_1LA1RC_1LB0RD_0RE0RC_1LE1LF_---1LG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA1LC_1RB0LD_0LE0LC_1RE1RF_---1RG_0RG1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5643_03 : ~halts (TM_from_str "1RB0LB_1LC1RE_0RB1LD_0LC0LG_0RA0LF_1LD0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_0LB1RD_0RC0RG_0LA0RF_1RD0LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5643_04 : ~halts (TM_from_str "1RB0LB_1LC1RE_0RB1LD_0LC0LG_0RA0LF_1RD0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_0LB1RD_0RC0RG_0LA0RF_1LD0LA_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5643_05 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LD0RC_1LE0LF_0RB1RE_---0LG_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RD0LC_1RE0RF_0LB1LE_---0RG_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5643_06 : ~halts (TM_from_str "1RB0LC_0LB1RC_1RD0RE_1LB1LF_0RD0RE_1LG0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RB1LC_1LD0LE_1RB1RF_0LD0LE_1RG0RA_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5643_07 : ~halts (TM_from_str "1RB0LC_0LC1LG_0LE1LD_1LB1RD_1RF0RF_1RC1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RG_0RE1RD_1RB1LD_1LF0LF_1LC1RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5643_08 : ~halts (TM_from_str "1RB0LC_0RC0LG_1LD1RA_1LE0LF_0RA0LA_1LB0RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RG_1RD1LA_1RE0RF_0LA0RA_1RB0LE_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5643_09 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0LG_1LE0LF_0RB0LF_1LA1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0RG_1RE0RF_0LB0RF_1RA1LA_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5643_10 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RA_1LE0LG_0RC1LF_0RD---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LA_1RE0RG_0LC1RF_0LD---_1RA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5643_11 : ~halts (TM_from_str "1RB0LC_0RC0RA_0LD0RC_1LE0LG_0RB1LF_0RD---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_0RD0LC_1RE0RG_0LB1RF_0LD---_1RA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5643_12 : ~halts (TM_from_str "1RB0LC_0RC1RA_0RD0RB_0RE0RG_1LF---_0LF1RA_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LA_0LD0LB_0LE0LG_1RF---_0RF1LA_1RG1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5643_13 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1LF_0RB0LG_1LC1RB_0RE1LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD1RF_0LB0RG_1RC1LB_0LE1RA_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5643_14 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0LB_0RE1LC_0RB---_1RB0RG_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0RB_0LE1RC_0LB---_1LB0LG_1RF1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5643_15 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0LG_0RE1LC_0RB---_1RB0RG_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0RG_0LE1RC_0LB---_1LB0LG_1RA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5643_16 : ~halts (TM_from_str "1RB0LC_1LA1LC_0LB0RD_---0RE_1LF1RG_1RE0LC_0LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RC_0RB0LD_---0LE_1RF1LG_1LE0RC_0RG0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5643_17 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD0LC_0RE1RG_0LB1RF_0RD---_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LA_1LD0RC_0LE1LG_0RB1LF_0LD---_1RG0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5643_18 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LD0LE_1RA1RF_0RD0LF_1RG1LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_0RD0RE_1LA1LF_0LD0RF_1LG1RC_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5643_19 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RD0LG_1RE1RF_1LC0RF_1RA---_0RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1LD0RG_1LE1LF_1RC0LF_1LA---_0LG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5643_20 : ~halts (TM_from_str "1RB0LC_1LB1RA_0LG1LD_0LE1LF_0RA---_0LG1LA_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1LA_0RG1RD_0RE1RF_0LA---_0RG1RA_1LE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5643_21 : ~halts (TM_from_str "1RB0LC_1LC0LE_0RD0LD_0RA1LA_---1LF_1RG0LE_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RE_0LD0RD_0LA1RA_---1RF_1LG0RE_1LA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5643_22 : ~halts (TM_from_str "1RB0LC_1LC1RB_0LE1LD_1LC1LA_0LF0RF_0RG---_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0RE1RD_1RC1RA_0RF0LF_0LG---_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5643_23 : ~halts (TM_from_str "1RB0LC_1LC1RB_0RF1LD_1LE1LA_0LF1LC_0LG0RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0LF1RD_1RE1RA_0RF1RC_0RG0LB_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5643_24 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LD0LB_0RE1LF_0RB1RA_0LA0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0RD0RB_0LE1RF_0LB1LA_0RA0RG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
