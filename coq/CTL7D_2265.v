(* CTL7D_2265.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2265) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2265_00 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA1LB_0RE0RA_0LA1RA_0RG1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA1RB_0LE0LA_0RA1LA_0LG1RG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2265_01 : ~halts (TM_from_str "1RB1RD_1LC0LF_1RA1LB_1RE0RA_0RF1RG_1RA0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RF_1LA1RB_1LE0LA_0LF1LG_1LA0RA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2265_02 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LD0LC_1LE0LG_1RF0RE_---1RB_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1RD0RC_1RE0RG_1LF0LE_---1LB_0RF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2265_03 : ~halts (TM_from_str "1RB1RD_1LC0RC_1LA1RC_---1RE_1RF0RA_1LG1LF_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LC_1RA1LC_---1LE_1LF0LA_1RG1RF_1RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2265_04 : ~halts (TM_from_str "1RB1RD_1LC0RF_---0RD_0RA0LE_1LA1LG_1RG1RF_1LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_---0LD_0LA0RE_1RA1RG_1LG1LF_1RE1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2265_05 : ~halts (TM_from_str "1RB1RD_1LC0RF_1LD1LC_0RE0LF_1RG0RB_0LA0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1RD1RC_0LE0RF_1LG0LB_0RA0RE_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2265_06 : ~halts (TM_from_str "1RB1RD_1LC0RF_1RA1LD_1LC0LE_1LD0RC_1RC1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_1LA1RD_1RC0RE_1RD0LC_1LC1LG_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2265_07 : ~halts (TM_from_str "1RB1RD_1LC1LA_1RA0LB_1LB0RE_0RF1RA_0RG1LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_1LA0RB_1RB0LE_0LF1LA_0LG1RF_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2265_08 : ~halts (TM_from_str "1RB1RD_1LC1LB_0LD0LC_0LE1RG_0RF---_1RF0RA_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_0RD0RC_0RE1LG_0LF---_1LF0LA_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2265_09 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RD0LB_0RA1RE_0LF1RF_0RG1RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LD0RB_0LA1LE_0RF1LF_0LG1LD_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2265_10 : ~halts (TM_from_str "1RB1RD_1LC1LE_1RD0RA_1LB1RC_0LF0LB_0LD0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_1LD0LA_1RB1LC_0RF0RB_0RD0RG_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2265_11 : ~halts (TM_from_str "1RB1RD_1LC1LF_0RA1LB_0RE0RE_1RG1RC_0LC0LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0LA1RB_0LE0LE_1LG1LC_0RC0RB_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2265_12 : ~halts (TM_from_str "1RB1RD_1LC1LG_0RA1LB_1RF1LE_1RC0LE_1RA0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RG_0LA1RB_1LF1RE_1LC0RE_1LA0LA_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2265_13 : ~halts (TM_from_str "1RB1RD_1LC1RA_0LF1LA_1RE0LG_1LF1RE_1LD0RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_0RF1RA_1LE0RG_1RF1LE_1RD0LB_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2265_14 : ~halts (TM_from_str "1RB1RD_1LC1RE_---0LD_1RA0LG_0LF0RD_1LA1LE_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LE_---0RD_1LA0RG_0RF0LD_1RA1RE_1RF0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2265_15 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LF1LD_0RE0LC_0RG0LB_1RB0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_1RF1RD_0LE0RC_0LG0RB_1LB0LA_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2265_16 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RG1LD_0RE0LC_---0LF_1RA0RB_0RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_1LG1RD_0LE0RC_---0RF_1LA0LB_0LG1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2265_17 : ~halts (TM_from_str "1RB1RD_1LC1RG_1RF1LD_1RE0LC_---0LF_0RF1RA_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1LF1RD_1LE0RC_---0RF_0LF1LA_0RG0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2265_18 : ~halts (TM_from_str "1RB1RD_1RC---_0RD0LF_1RE1RG_1RF0LG_1LC1LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0LD0RF_1LE1LG_1LF0RG_1RC1RF_0LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2265_19 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LA0LG_0RE0LD_1LC1RF_0LB---_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LA_1RA0RG_0LE0RD_1RC1LF_0RB---_1LG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2265_20 : ~halts (TM_from_str "1RB1RD_1RC0RC_0RD---_0LE0LG_1LF1RG_1RA0LD_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LC_0LD---_0RE0RG_1RF1LG_1LA0RD_1LF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2265_21 : ~halts (TM_from_str "1RB1RD_1RC1LC_0LA0LC_1LE1RF_1RF0LE_0RA1RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RC_0RA0RC_1RE1LF_1LF0RE_0LA1LG_---0RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2265_22 : ~halts (TM_from_str "1RB1RD_1RC1RA_1LB0RB_1LE1RE_1RF0LA_1LG---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LA_1RB0LB_1RE1LE_1LF0RA_1RG---_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2265_23 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LD0RA_1RF1LE_0LA0RD_1RB0LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LG_1RD0LA_1LF1RE_0RA0LD_1LB0RF_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2265_24 : ~halts (TM_from_str "1RB1RE_0LC---_1LD1LC_1RA0LA_0RG0RF_1RD1LD_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC---_1RD1RC_1LA0RA_0LG0LF_1LD1RD_0LC0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
