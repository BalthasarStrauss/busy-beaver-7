(* CTL7D_1597.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1597) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1597_00 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD0LD_1RA1LC_0RG1RF_0RA1RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1RC_1RD0RD_1LA1RC_0LG1LF_0LA1LF_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1597_01 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD0LD_1RA1LC_0RG1RF_0RA1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1RC_1RD0RD_1LA1RC_0LG1LF_0LA1LF_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1597_02 : ~halts (TM_from_str "1RB1RE_1LB1LC_1LD1LC_0RA0LD_---0RF_1RG1RF_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1RC_1RD1RC_0LA0RD_---0LF_1LG1LF_1LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1597_03 : ~halts (TM_from_str "1RB1RE_1LB1LC_1RD0RG_1LF0RA_0LF---_1LG0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1RC_1LD0LG_1RF0LA_0RF---_1RG0RG_1LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1597_04 : ~halts (TM_from_str "1RB1RE_1LB1RC_1LE1LD_1LC0LC_0RF1RG_---1RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1LC_1RE1RD_1RC0RC_0LF1LG_---1LG_1RC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1597_05 : ~halts (TM_from_str "1RB1RE_1LB1RC_1RA1LD_1LC0LC_0LF1RF_1RG0RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1LC_1LA1RD_1RC0RC_0RF1LF_1LG0LB_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1597_06 : ~halts (TM_from_str "1RB1RE_1LB1RC_1RA1LD_1LC0LC_0LF1RF_1RG0RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1LC_1LA1RD_1RC0RC_0RF1LF_1LG0LB_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1597_07 : ~halts (TM_from_str "1RB1RE_1LB1RC_1RA1LD_1LC0LC_0RC1RF_1RG0RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1LC_1LA1RD_1RC0RC_0LC1LF_1LG0LB_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1597_08 : ~halts (TM_from_str "1RB1RE_1LB1RC_1RA1LD_1LC0LC_1LC1RF_1RG0RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1LC_1LA1RD_1RC0RC_1RC1LF_1LG0LB_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1597_09 : ~halts (TM_from_str "1RB1RE_1LB1RC_1RD1LD_---0RE_1LG1RF_0LG0RA_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1LC_1LD1RD_---0LE_1RG1LF_0RG0LA_1RA1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1597_10 : ~halts (TM_from_str "1RB1RE_1LC---_---1LD_1RA0LG_1LE0RF_0LF1RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_---1RD_1LA0RG_1RE0LF_0RF1LA_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1597_11 : ~halts (TM_from_str "1RB1RE_1LC---_0LA1LD_1RA0RF_1LG0LD_1RD0LC_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_0RA1RD_1LA0LF_1RG0RD_1LD0RC_0RB0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1597_12 : ~halts (TM_from_str "1RB1RE_1LC---_0LD0LC_1RD0RA_0RA1RF_1RA0LG_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_0RD0RC_1LD0LA_0LA1LF_1LA0RG_1RC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1597_13 : ~halts (TM_from_str "1RB1RE_1LC---_0LD0LC_1RD0RA_1RC1RF_1RA0LG_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_0RD0RC_1LD0LA_1LC1LF_1LA0RG_1RC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1597_14 : ~halts (TM_from_str "1RB1RE_1LC---_0LD0LC_1RD0RA_1RG0LF_1LC1LF_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_0RD0RC_1LD0LA_1LG0RF_1RC1RF_1RG1LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1597_15 : ~halts (TM_from_str "1RB1RE_1LC---_0LD0LC_1RD0RE_1LF1RA_1LG0LD_0RG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_0RD0RC_1LD0LE_1RF1LA_1RG0RD_0LG0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1597_16 : ~halts (TM_from_str "1RB1RE_1LC---_0LD1LC_0RE0LF_1RA0RF_1RA0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_0RD1RC_0LE0RF_1LA0LF_1LA0RG_1RF1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1597_17 : ~halts (TM_from_str "1RB1RE_1LC---_0LD1LD_1RA0LG_1LE0RF_0LF0RC_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_0RD1RD_1LA0RG_1RE0LF_0RF0LC_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1597_18 : ~halts (TM_from_str "1RB1RE_1LC---_0LF1LD_1RA0LG_1LE0RF_0LC1RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_0RF1RD_1LA0RG_1RE0LF_0RC1LA_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1597_19 : ~halts (TM_from_str "1RB1RE_1LC---_0LG1LD_0RE0LD_1LC1RF_0RA1RE_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_0RG1RD_0LE0RD_1RC1LF_0LA1LE_1RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1597_20 : ~halts (TM_from_str "1RB1RE_1LC---_0RA0LD_1LE1LF_1RC1LG_0LE1LD_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_0LA0RD_1RE1RF_1LC1RG_0RE1RD_1LF0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1597_21 : ~halts (TM_from_str "1RB1RE_1LC---_0RA0LD_1LE1LF_1RC1LG_1RE1LD_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_0LA0RD_1RE1RF_1LC1RG_1LE1RD_1RF0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1597_22 : ~halts (TM_from_str "1RB1RE_1LC---_0RF0LD_1LE1LD_0RF1RF_1RA0LG_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_0LF0RD_1RE1RD_0LF1LF_1LA0RG_1LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1597_23 : ~halts (TM_from_str "1RB1RE_1LC---_0RG1LD_1LE1LF_0RA1RC_0LD0LB_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_0LG1RD_1RE1RF_0LA1LC_0RD0RB_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1597_24 : ~halts (TM_from_str "1RB1RE_1LC---_1LD0LB_0RA0LC_0RF0RC_1LC0RG_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RD0RB_0LA0RC_0LF0LC_1RC0LG_0LD0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
