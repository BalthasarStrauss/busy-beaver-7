(* CTL7D_2557.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2557) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2557_00 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0RG_0RE1LA_1LF1RD_1LC1RG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD0LG_0LE1RA_1RF1LD_1RC1LG_0RE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2557_01 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LA_0LA1LD_1RF0RD_1RA0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1RA_0RA1RD_1LF0LD_1LA0LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2557_02 : ~halts (TM_from_str "1RB0LC_0RC1LF_1RD0LD_0RE1LA_1LF0LB_1LG---_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RF_1LD0RD_0LE1RA_1RF0RB_1RG---_1LD0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2557_03 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD1LE_1RC1LD_1RG1LA_---0RE_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LF_1RD1RE_1LC1RD_1LG1RA_---0LE_1RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2557_04 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD1RD_1LE1LA_0RB1LF_0RG0RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LF_1RD1LD_1RE1RA_0LB1RF_0LG0LA_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2557_05 : ~halts (TM_from_str "1RB0LC_0RC1RG_1RD1LE_0LA---_1RF0LG_1LF0RE_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LG_1LD1RE_0RA---_1LF0RG_1RF0LE_1LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2557_06 : ~halts (TM_from_str "1RB0LC_1LA---_1LD0LG_0RE1LC_1RF1RE_0RA1LC_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1RD0RG_0LE1RC_1LF1LE_0LA1RC_1RA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2557_07 : ~halts (TM_from_str "1RB0LC_1LA0RA_1RD0LD_1LE0RG_---0LF_1LC1RB_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LA_1LD0RD_1RE0LG_---0RF_1RC1LB_1LD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2557_08 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RA0LA_1RE---_1RF1RG_1RG0LB_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1LA0RA_1LE---_1LF1LG_1LG0RB_1LC0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2557_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LB_0LB1LG_1RF1LD_0RA1RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD1RB_0RB1RG_1LF1RD_0LA1LA_0LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2557_10 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0RA_0LE1RA_1LB0LG_1RB0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD0LA_0RE1LA_1RB0RG_1LB0LA_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2557_11 : ~halts (TM_from_str "1RB0LC_1LA1LC_1LB1RD_1LE0RD_0RC0LF_1LG---_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RC_1RB1LD_1RE0LD_0LC0RF_1RG---_0RE0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2557_12 : ~halts (TM_from_str "1RB0LC_1LA1LD_0LB0LG_1LE1RE_1LB0RF_1RD0RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_0RB0RG_1RE1LE_1RB0LF_1LD0LD_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2557_13 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB1LC_0RG1RE_0RB1RF_1LA1RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB1RC_0LG1LE_0LB1LF_1RA1LD_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2557_14 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB1LF_1LG1RE_1RB0RF_1LC1RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB1RF_1RG1LE_1LB0LF_1RC1LE_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2557_15 : ~halts (TM_from_str "1RB0LC_1LA1LD_1RD0LA_1RB0RE_0LF1RF_1RG---_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_1LD0RA_1LB0LE_0RF1LF_1LG---_1LC0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2557_16 : ~halts (TM_from_str "1RB0LC_1LA1LE_1RD0LG_0LB1LB_1RF1LE_1LD0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RE_1LD0RG_0RB1RB_1LF1RE_1RD0LE_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2557_17 : ~halts (TM_from_str "1RB0LC_1LA1RB_0LD1RE_0RE1LC_0RB0LF_---0LG_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LB_0RD1LE_0LE1RC_0LB0RF_---0RG_0LB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2557_18 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA0LA_0RE1RG_1RF1RB_0LF1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1LA0RA_0LE1LG_1LF1LB_0RF1LA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2557_19 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LA_0LB0RG_0RF---_1LF0RC_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RA_0RB0LG_0LF---_1RF0LC_0RB1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2557_20 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD1LC_0LB1LF_0RD0RB_1LG1LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD1RC_0RB1RF_0LD0LB_1RG1RA_---0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2557_21 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD0LD_1LE1LC_1LA1RB_0RA0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_0RD0RD_1RE1RC_1RA1LB_0LA0LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2557_22 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD1LG_0LE0LD_1RE0RF_1RB1RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD1RG_0RE0RD_1LE0LF_1LB1LF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2557_23 : ~halts (TM_from_str "1RB0LC_1LB0RA_1RD1LC_1RE1LA_1LA0RF_1RG1LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB0LA_1LD1RC_1LE1RA_1RA0LF_1LG1RA_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2557_24 : ~halts (TM_from_str "1RB0LC_1LC---_1LF0LD_1RE0LC_1LA0RG_1LD1LF_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1RF0RD_1LE0RC_1RA0LG_1RD1RF_1LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
