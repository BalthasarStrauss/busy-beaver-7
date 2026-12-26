(* CTL7D_2218.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2218) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2218_00 : ~halts (TM_from_str "1RB0LA_1RC1LB_1RD0RB_1LE0RF_1LB0LE_1RG1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RB_1LD0LB_1RE0LF_1RB0RE_1LG1RG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2218_01 : ~halts (TM_from_str "1RB0LA_1RC1RC_1LD0RG_1LF1LE_0LD0LB_1RG---_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LC_1RD0LG_1RF1RE_0RD0RB_1LG---_1RG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2218_02 : ~halts (TM_from_str "1RB0LA_1RC1RE_0RD1RF_1LD1LB_1RA1LE_---0RG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LE_0LD1LF_1RD1RB_1LA1RE_---0LG_0LE1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2218_03 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD0RF_1RA1LE_0LF0RD_1RB1RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD0LF_1LA1RE_0RF0LD_1LB1LD_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2218_04 : ~halts (TM_from_str "1RB0LB_0LC0LF_---1LD_1LE1LA_1RB1LA_1RG1LF_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RF_---1RD_1RE1RA_1LB1RA_1LG1RF_0RC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2218_05 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RD1LD_0LB0LA_1RF---_1RB0RG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_1LD1RD_0RB0RA_1LF---_1LB0LG_1RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2218_06 : ~halts (TM_from_str "1RB0LB_0LC1LD_0RE1LD_1LC0LA_1LF1RE_---0LG_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RD_0LE1RD_1RC0RA_1RF1LE_---0RG_1LD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2218_07 : ~halts (TM_from_str "1RB0LB_0LC1LE_0RF0LD_1LA1RC_1LG1RF_1LC1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RE_0LF0RD_1RA1LC_1RG1LF_1RC1LF_---1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2218_08 : ~halts (TM_from_str "1RB0LB_0RC0LA_1LD1RC_0LA1LE_0RB1LF_1LG0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RA_1RD1LC_0RA1RE_0LB1RF_1RG0RD_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2218_09 : ~halts (TM_from_str "1RB0LB_0RC1LA_1RD0RA_1LE0LD_1RG1RF_---1LD_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RA_1LD0LA_1RE0RD_1LG1LF_---1RD_1LB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2218_10 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD0RG_0LE1LE_1LG1RF_1RG---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1RD0LG_0RE1RE_1RG1LF_1LG---_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2218_11 : ~halts (TM_from_str "1RB0LB_0RC1LD_0RD1RF_0LE0LA_1LF1LE_1RC0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RD_0LD1LF_0RE0RA_1RF1RE_1LC0RG_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2218_12 : ~halts (TM_from_str "1RB0LB_0RC1LD_1LA---_1LE1RE_1RG1RF_1LA0LF_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RD_1RA---_1RE1LE_1LG1LF_1RA0RF_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2218_13 : ~halts (TM_from_str "1RB0LB_0RC1RD_0LD0RF_1LE---_1LG0LA_1RE1RA_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LD_0RD0LF_1RE---_1RG0RA_1LE1LA_1LA1RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2218_14 : ~halts (TM_from_str "1RB0LB_0RC1RF_1RD0LG_1LE0LG_1RA0LD_0RE---_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LF_1LD0RG_1RE0RG_1LA0RD_0LE---_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2218_15 : ~halts (TM_from_str "1RB0LB_1LA1RC_1LD0RE_0RG0LC_1RF---_0RG0RD_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA1LC_1RD0LE_0LG0RC_1LF---_0LG0LD_1LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2218_16 : ~halts (TM_from_str "1RB0LB_1LC0LA_0RD1LA_1RG1RE_0RF---_0RA0LC_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_0LD1RA_1LG1LE_0LF---_0LA0RC_1LF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2218_17 : ~halts (TM_from_str "1RB0LB_1LC0LA_1RD1RC_1LA0RE_1RF0RG_1LC0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_1LD1LC_1RA0LE_1LF0LG_1RC0RC_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2218_18 : ~halts (TM_from_str "1RB0LB_1LC0LA_1RD1RC_1LA0RE_1RF0RG_1RC1RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_1LD1LC_1RA0LE_1LF0LG_1LC1LD_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2218_19 : ~halts (TM_from_str "1RB0LB_1LC0LF_0LA1RD_1LF0RE_0RD0RA_0LG1RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RF_0RA1LD_1RF0LE_0LD0LA_0RG1LB_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2218_20 : ~halts (TM_from_str "1RB0LB_1LC0RA_1RA1LD_1RE1LF_---0RC_0LG1LF_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LA_1LA1RD_1LE1RF_---0LC_0RG1RF_0LB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2218_21 : ~halts (TM_from_str "1RB0LB_1LC0RE_---0LD_1LA0LF_1LF0RG_1LD1RG_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_---0RD_1RA0RF_1RF0LG_1RD1LG_1LA1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2218_22 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RE0LD_1LA1LF_0RA0RF_1RE1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1LE0RD_1RA1RF_0LA0LF_1LE1RG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2218_23 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA1LD_1LE---_0LC1LB_1LD0RG_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA1RD_1RE---_0RC1RB_1RD0LG_0LF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2218_24 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LA1LD_0LE---_1LF1LB_1RG0RA_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_1RA1RD_0RE---_1RF1RB_1LG0LA_1RE0LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
