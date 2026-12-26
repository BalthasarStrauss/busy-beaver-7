(* CTL7D_2238.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2238) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2238_00 : ~halts (TM_from_str "1RB0RD_0LC1RB_1LD1LC_1RE0LB_1LC0RF_0RG1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LB_1RD1RC_1LE0RB_1RC0LF_0LG1LA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2238_01 : ~halts (TM_from_str "1RB0RD_0RC0LE_0RD0LA_1LE0LA_1LF0LG_1LB1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RE_0LD0RA_1RE0RA_1RF0RG_1RB1LD_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2238_02 : ~halts (TM_from_str "1RB0RD_0RC0RA_1LD1LG_0LE0RE_1LA0LF_1LC---_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LA_1RD1RG_0RE0LE_1RA0RF_1RC---_0LD1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2238_03 : ~halts (TM_from_str "1RB0RD_0RC0RF_1LD1LG_0LE0RE_1RF0LC_0RA---_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LF_1RD1RG_0RE0LE_1LF0RC_0LA---_0RC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2238_04 : ~halts (TM_from_str "1RB0RD_0RC1RF_1RD0LA_1LE1RD_0LA1LF_1LB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LF_1LD0RA_1RE1LD_0RA1RF_1RB1RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2238_05 : ~halts (TM_from_str "1RB0RD_1LC---_1LD0RC_0LE1LD_1RF0LF_0RG1LA_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1RD0LC_0RE1RD_1LF0RF_0LG1RA_1RC0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2238_06 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RA1LB_1RA0RE_1LG0RF_1RD1RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RB_1LA1RB_1LA0LE_1RG0LF_1LD1LE_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2238_07 : ~halts (TM_from_str "1RB0RD_1LC0LD_1RA1LD_1LE0RG_0LF---_0RB1LB_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RD_1LA1RD_1RE0LG_0RF---_0LB1RB_1LA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2238_08 : ~halts (TM_from_str "1RB0RD_1LC0LD_1RE0LD_1LB1LC_1RG0RF_1RA0RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RD_1LE0RD_1RB1RC_1LG0LF_1LA0LC_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2238_09 : ~halts (TM_from_str "1RB0RD_1LC0LF_0LD0LB_1RE1RG_1RA1LC_0LC1LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RF_0RD0RB_1LE1LG_1LA1RC_0RC1RC_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2238_10 : ~halts (TM_from_str "1RB0RD_1LC0RA_0LD1LB_0RE0LD_1LF1RF_0LG---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_0RD1RB_0LE0RD_1RF1LF_0RG---_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2238_11 : ~halts (TM_from_str "1RB0RD_1LC0RA_1RF0LD_1LE1RD_1LC0LE_---0RG_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1LF0RD_1RE1LD_1RC0RE_---0LG_1LB0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2238_12 : ~halts (TM_from_str "1RB0RD_1LC0RD_1LD0LD_1RE0LF_1RA1LC_0LG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LD_1RD0RD_1LE0RF_1LA1RC_0RG0RC_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2238_13 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_0RF0LE_0RG1RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_0LF0RE_0LG1LC_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2238_14 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_1RF---_0RC1RG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_1LF---_0LC1LG_1LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2238_15 : ~halts (TM_from_str "1RB0RD_1LC0RF_0RA0LD_1LE0RG_0LC0LB_0RC1RD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0LA0RD_1RE0LG_0RC0RB_0LC1LD_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2238_16 : ~halts (TM_from_str "1RB0RD_1LC0RF_1LD1LB_0LE0LG_1LA0LA_1RB1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1RD1RB_0RE0RG_1RA0RA_1LB1LA_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2238_17 : ~halts (TM_from_str "1RB0RD_1LC1LC_1RE1LD_1LC0LB_---1RF_0RA1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RC_1LE1RD_1RC0RB_---1LF_0LA1LG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2238_18 : ~halts (TM_from_str "1RB0RD_1LC1LE_1LD1LC_0RE1LE_0RF0LF_1RG0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_1RD1RC_0LE1RE_0LF0RF_1LG0RB_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2238_19 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_0RE1RD_0LC0LF_1LC1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_1LA0RB_0LE1LD_0RC0RF_1RC1LG_0LF---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2238_20 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RD0LB_1RG1RE_1LB1RA_0RG0RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_1LD0RB_1LG1LE_1RB1LA_0LG0LG_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2238_21 : ~halts (TM_from_str "1RB0RD_1LC1RA_0LF1LD_0RE0RG_1RC1RA_1LD0LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_0RF1RD_0LE0LG_1LC1LA_1RD0RB_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2238_22 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LE0RD_0RC1RC_1LG0LF_0LG---_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_1RE0LD_0LC1LC_1RG0RF_0RG---_1LG0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2238_23 : ~halts (TM_from_str "1RB0RD_1LC1RD_1LE0RA_1RC0LC_1LD1LF_0LG0LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LD_1RE0LA_1LC0RC_1RD1RF_0RG0RC_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2238_24 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LF1RA_1RE0LE_0RB1LG_0LD1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RF1LA_1LE0RE_0LB1RG_0RD1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
