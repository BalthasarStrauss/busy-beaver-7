(* CTL7D_2054.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2054) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2054_00 : ~halts (TM_from_str "1RB0LE_1RC---_1RD1LD_0LE1LD_1RF0LF_0RG1LA_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD1RD_0RE1RD_1LF0RF_0LG1RA_1RB1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2054_01 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD1LA_1RE1LC_0RF1RE_0RG1RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RD_1RD1RA_1LE1RC_0LF1LE_0LG1LC_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2054_02 : ~halts (TM_from_str "1RB0LE_1RC0LD_1RD0LG_1LA1RF_1LA0LA_0RG---_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RD_1LD0RG_1RA1LF_1RA0RA_0LG---_1RF1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2054_03 : ~halts (TM_from_str "1RB0LE_1RC0LD_1RD1RC_1LA1RF_1LA0LA_0RG---_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RD_1LD1LC_1RA1LF_1RA0RA_0LG---_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2054_04 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD1RF_1LD0LA_1LA0LA_---0RG_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD1LF_1RD0RA_1RA0RA_---0LG_1RC0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2054_05 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RD_1LA0RE_0LA0LF_1RG1LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LD_1RA0LE_0RA0RF_1LG1RE_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2054_06 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1LA_1LC1RF_1LD0RE_---1RG_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1RA_1RC1LF_1RD0LE_---1LG_0LB1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2054_07 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LC0LB_1RE1LD_1RG1LF_---0LA_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RC0RB_1LE1RD_1LG1RF_---0RA_1RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2054_08 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD---_1LE0RG_1LA1LD_0RF1RG_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_0LD---_1RE0LG_1RA1RD_0LF1LG_1LA1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2054_09 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LF_1LA0RE_1LA0LA_1RB1RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0RF_1RA0LE_1RA0RA_1LB1LG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2054_10 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1LC_1RE1LF_1LC0LG_1RB1LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1RC_1LE1RF_1RC0RG_1LB1RA_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2054_11 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1LD_1LA0RE_1LA0LA_1RB0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1RD_1RA0LE_1RA0RA_1LB0LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2054_12 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1RF_0LE0LG_1LB1LE_1RE0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1LF_0RE0RG_1RB1RE_1LE0RD_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2054_13 : ~halts (TM_from_str "1RB0LE_1RC1LE_0RD1RG_1RE0RA_1LF1LF_1RG1LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RE_0LD1LG_1LE0LA_1RF1RF_1LG1RA_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2054_14 : ~halts (TM_from_str "1RB0LE_1RC1LG_1LD0RA_1RF1LC_0LB0LC_---0RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RG_1RD0LA_1LF1RC_0RB0RC_---0LG_1LA1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2054_15 : ~halts (TM_from_str "1RB0LE_1RC1RC_0RD0RF_1LE1RA_0LF1LA_1RG0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LC_0LD0LF_1RE1LA_0RF1RA_1LG0LD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2054_16 : ~halts (TM_from_str "1RB0LE_1RC1RC_0RD1LG_1LE1RF_1LA0LB_0RC0RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LC_0LD1RG_1RE1LF_1RA0RB_0LC0LE_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2054_17 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LC0RD_1RE1RG_1LA1LG_0RC---_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0RC0LD_1LE1LG_1RA1RG_0LC---_0LA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2054_18 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0LB_1LE1LE_1LA0LD_1RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD0RB_1RE1RE_1RA0RD_1LA1LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2054_19 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0LF_1LE1LE_1LA0LD_0RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0RF_1RE1RE_1RA0RD_0LA1LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2054_20 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1RD_1RB0LA_1RF1LA_1RD1LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD1LD_1LB0RA_1LF1RA_1LD1RF_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2054_21 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD---_1LA1LE_0LF1LD_1RA1RF_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD---_1RA1RE_0RF1RD_1LA1LF_0RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2054_22 : ~halts (TM_from_str "1RB0LE_1RC1RG_1RD1RE_1LA0RF_0RB0LA_0LC1RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1LD1LE_1RA0LF_0LB0RA_0RC1LD_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2054_23 : ~halts (TM_from_str "1RB0LF_0LC0LE_1LD1LC_1RE0RA_---0RF_0LG0RC_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RE_1RD1RC_1LE0LA_---0LF_0RG0LC_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2054_24 : ~halts (TM_from_str "1RB0LF_0LC0RC_0LG1RD_1LC1RE_1LA0RE_0LA0LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LC_0RG1LD_1RC1LE_1RA0LE_0RA0RD_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
