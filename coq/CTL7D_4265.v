(* CTL7D_4265.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4265) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4265_00 : ~halts (TM_from_str "1RB1RE_0LC1LB_1LE0LD_0RC1LF_1RA1LG_---0RB_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RB_1RE0RD_0LC1RF_1LA1RG_---0LB_0LB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4265_01 : ~halts (TM_from_str "1RB1RE_0LC1LB_1LE0LD_1RE1LF_1RA1LG_---0RB_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RB_1RE0RD_1LE1RF_1LA1RG_---0LB_0LB0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4265_02 : ~halts (TM_from_str "1RB1RE_0LC1RG_1RF1LD_1RE0LC_1LC1RF_1LC0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LG_1LF1RD_1LE0RC_1RC1LF_1RC0LA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4265_03 : ~halts (TM_from_str "1RB1RE_0RC0LD_1LD1RA_1LB0LD_1RA1RF_0LA0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_1RD1LA_1RB0RD_1LA1LF_0RA0RG_---1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4265_04 : ~halts (TM_from_str "1RB1RE_0RC0LF_0RD1RB_1RE1RB_1LB---_1LG0LD_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RF_0LD1LB_1LE1LB_1RB---_1RG0RD_0RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4265_05 : ~halts (TM_from_str "1RB1RE_0RC1LD_0LD1RF_1LE0LB_1RA0LC_0RG---_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1RD_0RD1LF_1RE0RB_1LA0RC_0LG---_1LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4265_06 : ~halts (TM_from_str "1RB1RE_0RC1RB_1LD0LE_1LA0RB_1LD1LF_1LG1LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LB_1RD0RE_1RA0LB_1RD1RF_1RG1RC_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4265_07 : ~halts (TM_from_str "1RB1RE_1LB0RC_1LD1LC_1RA0LC_1LF0RB_---0RG_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB0LC_1RD1RC_1LA0RC_1RF0LB_---0LG_0RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4265_08 : ~halts (TM_from_str "1RB1RE_1LC---_0LG1RD_1LF1LE_1LD0RA_0RF0LC_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_0RG1LD_1RF1RE_1RD0LA_0LF0RC_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4265_09 : ~halts (TM_from_str "1RB1RE_1LC---_1LE1LD_0LC0LG_0RA1RF_1LC0LA_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RE1RD_0RC0RG_0LA1LF_1RC0RA_1LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4265_10 : ~halts (TM_from_str "1RB1RE_1LC---_1LE1LD_0LE1LC_1RF1LG_0RA0LC_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RE1RD_0RE1RC_1LF1RG_0LA0RC_1RD0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4265_11 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LD0LC_1RD1LB_0RF1RG_1LE1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0RD0RC_1LD1RB_0LF1LG_1RE1LA_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4265_12 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LD0LC_1RD1LB_0RF1RG_1LG1RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0RD0RC_1LD1RB_0LF1LG_1RG1LA_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4265_13 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LF1LD_0RB---_1LF1LB_0LG0LE_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RF1RD_0LB---_1RF1RB_0RG0RE_1LD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4265_14 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE---_1LF0LB_1LC0LG_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE---_1RF0RB_1RC0RG_0LD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4265_15 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE---_1LF0LB_1LC1LG_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE---_1RF0RB_1RC1RG_1RF0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4265_16 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LD_1RG1RF_0RC---_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RD_1LG1LF_0LC---_1LB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4265_17 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1LF_1RG1RF_0RC---_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RF_1LG1LF_0LC---_0RC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4265_18 : ~halts (TM_from_str "1RB1RE_1LC1LD_1RA1LD_1LC0LC_0RG1RF_0RA1RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RD_1LA1RD_1RC0RC_0LG1LF_0LA1LF_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4265_19 : ~halts (TM_from_str "1RB1RE_1LC1RA_---1LD_1RB0LD_0RF1LD_0RG1RC_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_---1RD_1LB0RD_0LF1RD_0LG1LC_1RA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4265_20 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LD0LC_1LE1LD_1RF0LB_0RG0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0RD0RC_1RE1RD_1LF0RB_0LG0RA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4265_21 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RA0LD_1LC1LF_1RC0RG_1LC0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1LA0RD_1RC1RF_1LC0LG_1RC0RC_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4265_22 : ~halts (TM_from_str "1RB1RE_1LC1RG_1RD1LD_1RA0LC_0RF0RC_1RC0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1LD1RD_1LA0RC_0LF0LC_1LC0RB_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4265_23 : ~halts (TM_from_str "1RB1RE_1RC0LC_0LD1LB_0RE1LC_1LF---_0RG0LC_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RC_0RD1RB_0LE1RC_1RF---_0LG0RC_0LA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4265_24 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD1RF_1LA---_0LG1LF_1LE0RC_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RE_1LD1LF_1RA---_0RG1RF_1RE0LC_0RB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
