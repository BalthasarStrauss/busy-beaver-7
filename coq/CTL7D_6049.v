(* CTL7D_6049.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6049) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6049_00 : ~halts (TM_from_str "1RB0RC_0RC0RE_1LD0RB_0LD1RA_1LF---_0LG1LD_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LE_1RD0LB_0RD1LA_1RF---_0RG1RD_1RF0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6049_01 : ~halts (TM_from_str "1RB0RC_0RC1RB_1LD0LE_1LE0LG_0RA1LF_1LA0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1LB_1RD0RE_1RE0RG_0LA1RF_1RA0RC_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6049_02 : ~halts (TM_from_str "1RB0RC_1LA1LA_---0RD_0RE1RD_1LF0LE_1LG1LA_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1RA_---0LD_0LE1LD_1RF0RE_1RG1RA_0RA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6049_03 : ~halts (TM_from_str "1RB0RC_1LB1RA_0LD0RA_1LE0LG_1LF0LD_0RA0LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1LA_0RD0LA_1RE0RG_1RF0RD_0LA0RF_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6049_04 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RD1RC_1LB0LC_0LG1LF_1RA0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RE_1LD1LC_1RB0RC_0RG1RF_1LA0RB_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6049_05 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LD1LC_0RE1LD_1RB0RG_1RE1RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_0RD1RC_0LE1RD_1LB0LG_1LE1LA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6049_06 : ~halts (TM_from_str "1RB0RC_1RC---_1LD0RB_0RF0LE_0LA1LD_1RA1RG_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD0LB_0LF0RE_0RA1RD_1LA1LG_1RE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6049_07 : ~halts (TM_from_str "1RB0RC_1RC---_1LD0RF_1LD1LE_0LE1RA_0RB0RG_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD0LF_1RD1RE_0RE1LA_0LB0LG_0LF0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6049_08 : ~halts (TM_from_str "1RB0RC_1RC0RF_1LD1RA_1LE1LE_0LF1LC_0RG0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LF_1RD1LA_1RE1RE_0RF1RC_0LG0RD_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6049_09 : ~halts (TM_from_str "1RB0RD_0LC---_0LD1RC_0RG1RE_1LF1RG_1RD0LF_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC---_0RD1LC_0LG1LE_1RF1LG_1LD0RF_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6049_10 : ~halts (TM_from_str "1RB0RD_1LC0LB_1LE0RA_1LB1RF_0RC1LG_1RA1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RB_1RE0LA_1RB1LF_0LC1RG_1LA1LF_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6049_11 : ~halts (TM_from_str "1RB0RD_1LC1LF_0RA1LB_1RG0RE_0RF1RE_0LA0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_0LA1RB_1LG0LE_0LF1LE_0RA0RB_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6049_12 : ~halts (TM_from_str "1RB0RD_1LC1LG_0LC1RA_1RE0RF_1LA0RA_0RB0RE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_0RC1LA_1LE0LF_1RA0LA_0LB0LE_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6049_13 : ~halts (TM_from_str "1RB0RD_1LC1RB_1LG0LD_1LE0RB_1LF---_0LC0LG_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LB_1RG0RD_1RE0LB_1RF---_0RC0RG_1LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6049_14 : ~halts (TM_from_str "1RB0RD_1LC1RF_0RE0LD_0LC0LB_1LA0RF_0RA1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_0LE0RD_0RC0RB_1RA0LF_0LA1LG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6049_15 : ~halts (TM_from_str "1RB0RD_1RC---_0RD0RA_1RE0RE_1LF1LC_0LE1LG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_0LD0LA_1LE0LE_1RF1RC_0RE1RG_0RG1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6049_16 : ~halts (TM_from_str "1RB0RD_1RC1LF_1LC0LA_0RE1LG_1LB1RE_1LD0LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RF_1RC0RA_0LE1RG_1RB1LE_1RD0RB_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6049_17 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LD1LC_0LF1LE_0LG0LA_0RA0RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_1RD1RC_0RF1RE_0RG0RA_0LA0LC_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6049_18 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LD1LC_1RB1LE_0LF0LA_1RE1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_1RD1RC_1LB1RE_0RF0RA_1LE1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6049_19 : ~halts (TM_from_str "1RB0RE_0LC1RA_0LA1LD_0RB1LC_0RF1LB_1LB1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_0RA1RD_0LB1RC_0LF1RB_1RB1LG_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6049_20 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RC_0LA1LB_0RC---_0LE1LG_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD1LC_0RA1RB_0LC---_0RE1RG_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6049_21 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD1RB_1LC0RB_0RF0RB_1LG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD1LB_1RC0LB_0LF0LB_1RG---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6049_22 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LF1LD_0RA0RC_0RB1RE_1LG1LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1RF1RD_0LA0LC_0LB1LE_1RG1RB_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6049_23 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LF1LD_0RA0RC_0RB1RE_1LG1LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1RF1RD_0LA0LC_0LB1LE_1RG1RB_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6049_24 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LD1LB_0RA0LC_1RA1RF_0RC1RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1RD1RB_0LA0RC_1LA1LF_0LC1LA_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
