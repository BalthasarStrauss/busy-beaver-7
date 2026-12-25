(* CTL7D_103.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 103) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_103_00 : ~halts (TM_from_str "1RB0RE_1LC1RF_---1LD_1RE1LA_1RA0LF_0RD1LG_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_---1RD_1LE1RA_1LA0RF_0LD1RG_1RE1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_103_01 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LE0LD_0LE1LC_1RA0RG_0RB0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_0RE0RD_0RE1RC_1LA0LG_0LB0LA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_103_02 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LF1LD_1RA0LD_1LC0LD_1RG0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_0RF1RD_1LA0RD_1RC0RD_1LG0LE_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_103_03 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD1LC_0LE1LB_1RF1RA_0RA0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD1RC_0RE1RB_1LF1LA_0LA0LG_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_103_04 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA0LD_0LB0RG_0LD0RD_0LG---_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1LA0RD_0RB0LG_0RD0LD_0RG---_1RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_103_05 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LD1LD_0RE1LB_1RF1LC_1RA0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_0RD1RD_0LE1RB_1LF1RC_1LA0LA_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_103_06 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD0LC_1RA0LD_1RE1RF_0RD1RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD0RC_1LA0RD_1LE1LF_0LD1LC_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_103_07 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RA0LD_0LB0RF_0LA0RD_1LB1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LA0RD_0RB0LF_0RA0LD_1RB1LA_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_103_08 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RA0LD_0LB0RF_0LA0RD_1LB1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LA0RD_0RB0LF_0RA0LD_1RB1LA_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_103_09 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RA0LD_0LB0RF_0LA0RD_1LB1RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LA0RD_0RB0LF_0RA0LD_1RB1LA_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_103_10 : ~halts (TM_from_str "1RB0RE_1LC1RG_1RA0LD_0LB0RF_0LA0RD_1LB1RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1LA0RD_0RB0LF_0RA0LD_1RB1LA_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_103_11 : ~halts (TM_from_str "1RB0RE_1RC---_1LD1LC_1RG0LE_1RD1LF_1RA0LC_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1RD1RC_1LG0RE_1LD1RF_1LA0RC_0LF1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_103_12 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0LF_1LE0LC_1RA1RF_0RA0LG_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1LD0RF_1RE0RC_1LA1LF_0LA0RG_1RG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_103_13 : ~halts (TM_from_str "1RB0RE_1RC0LB_0LD0RG_0LE1LD_0RF0LB_1RG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_0RD0LG_0RE1RD_0LF0RB_1LG---_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_103_14 : ~halts (TM_from_str "1RB0RE_1RC0LF_0RD1LE_1LB1RG_1RA0LB_1LE0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_0LD1RE_1RB1LG_1LA0RB_1RE0RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_103_15 : ~halts (TM_from_str "1RB0RE_1RC0LF_1RD0LE_1LE1RA_1RG1LC_---0RG_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RF_1LD0RE_1RE1LA_1LG1RC_---0LG_0RD0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_103_16 : ~halts (TM_from_str "1RB0RE_1RC0LG_0RD1LG_1LD1RE_1RA1RF_---1LG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RG_0LD1RG_1RD1LE_1LA1LF_---1RG_1RE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_103_17 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0RA_1LF0LE_0RG0LD_1RB1LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD0LA_1RF0RE_0LG0RD_1LB1RC_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_103_18 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD0RA_1LF0LE_1RG0LD_1RC1LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD0LA_1RF0RE_1LG0RD_1LC1RC_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_103_19 : ~halts (TM_from_str "1RB0RE_1RC0RB_0LD0RF_1LE0LE_1LA0LD_0RG---_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LB_0RD0LF_1RE0RE_1RA0RD_0LG---_1RC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_103_20 : ~halts (TM_from_str "1RB0RE_1RC0RD_1RD1LC_1LE0RE_1RA0LF_1RC0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LD_1LD1RC_1RE0LE_1LA0RF_1LC0RG_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_103_21 : ~halts (TM_from_str "1RB0RE_1RC0RF_0LD1LG_0LE1RE_1LF1LC_1RB1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_0RD1RG_0RE1LE_1RF1RC_1LB1RA_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_103_22 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD0LE_1RG1LC_0RF1LF_0LA0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD0RE_1LG1RC_0LF1RF_0RA0RD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_103_23 : ~halts (TM_from_str "1RB0RE_1RC0RF_1RD0RA_0LE1RG_0RA1LF_0LD1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_1LD0LA_0RE1LG_0LA1RF_0RD1RE_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_103_24 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0LF_1RA0LE_1RD0LC_1LD0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD0RF_1LA0RE_1LD0RC_1RD0RD_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
