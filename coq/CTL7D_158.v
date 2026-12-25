(* CTL7D_158.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 158) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_00 : ~halts (TM_from_str "1RB1RD_1LC1LG_0RA0LD_0RE1LF_1LB1RE_---1LG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RG_0LA0RD_0LE1RF_1RB1LE_---1RG_1LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_01 : ~halts (TM_from_str "1RB1RD_1LC1RB_1RA0LD_0RE0LF_1LF1RG_1LB0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_1LA0RD_0LE0RF_1RF1LG_1RB0LD_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_02 : ~halts (TM_from_str "1RB1RD_1LC1RC_0RB0RA_1LE1LF_---1LF_0LG0LD_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LC_0LB0LA_1RE1RF_---1RF_0RG0RD_1RC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_03 : ~halts (TM_from_str "1RB1RD_1LC1RE_1RA0LB_0RA0LF_0RD---_1LG0LD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_1LA0RB_0LA0RF_0LD---_1RG0RD_1LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_04 : ~halts (TM_from_str "1RB1RD_1LC1RF_0RA1RA_1LE1RG_0LA0LF_0RD0LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_0LA1LA_1RE1LG_0RA0RF_0LD0RB_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_05 : ~halts (TM_from_str "1RB1RD_1LC1RF_0RE0RA_1RC0RG_1LF---_1LD0LC_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_0LE0LA_1LC0LG_1RF---_1RD0RC_0RA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_158_06 : ~halts (TM_from_str "1RB1RD_1LC1RG_0LE0RA_0RB0LD_1LD1LF_0LG---_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_0RE0LA_0LB0RD_1RD1RF_0RG---_0LC1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_07 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0RA1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_08 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0RA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_09 : ~halts (TM_from_str "1RB1RD_1RC---_1LD0LD_0RG0LE_0LG1LF_1LD0LA_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1RD0RD_0LG0RE_0RG1RF_1RD0RA_0LA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_10 : ~halts (TM_from_str "1RB1RD_1RC---_1RD0LC_1LE0RG_0LF1LE_0LA0LD_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1LD0RC_1RE0LG_0RF1RE_0RA0RD_0RF1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_11 : ~halts (TM_from_str "1RB1RD_1RC0LA_1LA0LD_0LE1LC_0LA1RF_0RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_1RA0RD_0RE1RC_0RA1LF_0LE1LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_12 : ~halts (TM_from_str "1RB1RD_1RC0LA_1LA0LD_0LE1LC_0LA1RF_0RE1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_1RA0RD_0RE1RC_0RA1LF_0LE1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_13 : ~halts (TM_from_str "1RB1RD_1RC0LA_1LA0LD_0LE1LC_0LA1RF_0RG---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_1RA0RD_0RE1RC_0RA1LF_0LG---_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_14 : ~halts (TM_from_str "1RB1RD_1RC0LB_0RD0RB_1LE1RA_0LF0RC_0LG1LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RB_0LD0LB_1RE1LA_0RF0LC_0RG1RD_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_15 : ~halts (TM_from_str "1RB1RD_1RC0LB_1LA0RG_---0LE_1LF1LE_0RG1RB_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RB_1RA0LG_---0RE_1RF1RE_0LG1LB_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_16 : ~halts (TM_from_str "1RB1RD_1RC0LC_0LD0LF_0RE1LB_1RA0RD_1LG1LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RC_0RD0RF_0LE1RB_1LA0LD_1RG1RE_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_17 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LA0LD_0LE1LC_0LA1RF_0RE0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_1RA0RD_0RE1RC_0RA1LF_0LE0LG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_18 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LA0LD_0LE1LC_0LA1RF_0RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_1RA0RD_0RE1RC_0RA1LF_0LE1LG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_19 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LA0LD_0LE1LC_0LA1RF_0RG---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_1RA0RD_0RE1RC_0RA1LF_0LG---_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_20 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LA0LD_0LF1LC_0LA1RF_0LA1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_1RA0RD_0RF1RC_0RA1LF_0RA1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_21 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LA0LD_0LG1LC_0RG1RF_0LA---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_1RA0RD_0RG1RC_0LG1LF_0RA---_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_22 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LA0LD_0LG1LC_0RG1RF_0RG---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_1RA0RD_0RG1RC_0LG1LF_0LG---_0RA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_23 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LA1LE_0RF1LB_1LB0LD_1RA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_1RA1RE_0LF1RB_1RB0RD_1LA0LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_158_24 : ~halts (TM_from_str "1RB1RD_1RC0LF_0LD0RA_1RA1LE_0LG1LB_0LE1LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RF_0RD0LA_1LA1RE_0RG1RB_0RE1RE_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
