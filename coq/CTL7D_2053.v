(* CTL7D_2053.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2053) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2053_00 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RB_1LA1RF_0LF0LC_1LA0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1LB_1RA1LF_0RF0RC_1RA0LB_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2053_01 : ~halts (TM_from_str "1RB0LE_0RC1LC_1RD0RA_1LA1LA_1LF---_0LA0LG_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RC_1LD0LA_1RA1RA_1RF---_0RA0RG_1LF1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2053_02 : ~halts (TM_from_str "1RB0LE_0RC1RB_1LD1RG_0RE0LD_1LD1LF_0LG---_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1RD1LG_0LE0RD_1RD1RF_0RG---_1LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2053_03 : ~halts (TM_from_str "1RB0LE_0RC1RC_1LD1LG_1LA0RF_1LA0LA_1LE1RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LC_1RD1RG_1RA0LF_1RA0RA_1RE1LB_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2053_04 : ~halts (TM_from_str "1RB0LE_0RC1RC_1RD0LA_0RE0RG_1LF1LA_1LB1LF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LC_1LD0RA_0LE0LG_1RF1RA_1RB1RF_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2053_05 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD1RG_1LE---_1LA1LF_1LA0LC_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD1LG_1RE---_1RA1RF_1RA0RC_0LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2053_06 : ~halts (TM_from_str "1RB0LE_1LB1RC_0LF0RD_1LE1RG_1LA0LA_---0RA_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_0RF0LD_1RE1LG_1RA0RA_---0LA_0RA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2053_07 : ~halts (TM_from_str "1RB0LE_1LC---_1RG1RD_0RF1LA_1RD0LD_1LC1RD_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1LG1LD_0LF1RA_1LD0RD_1RC1LD_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2053_08 : ~halts (TM_from_str "1RB0LE_1LC0LC_1RD1LC_1LA0RC_1LF1RB_---0LG_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RC_1LD1RC_1RA0LC_1RF1LB_---0RG_0RA1RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2053_09 : ~halts (TM_from_str "1RB0LE_1LC0LG_1RF0LD_1LE0LF_1LB---_1LA0RG_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RG_1LF0RD_1RE0RF_1RB---_1RA0LG_0LA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2053_10 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0RC_1RC0LA_1RF---_0LG1LG_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0LC_1LC0RA_1LF---_0RG1RG_0RB0RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2053_11 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RA0LD_1RC1LG_1RC1LF_---1LA_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1LA0RD_1LC1RG_1LC1RF_---1RA_0LC1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2053_12 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LF0LD_1RA0LG_0RC1RF_1RA---_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1RF0RD_1LA0RG_0LC1LF_1LA---_1LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2053_13 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RF0LD_1RA0LC_1RF1RG_0LE1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1LF0RD_1LA0RC_1LF1LG_0RE1LB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2053_14 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LA1LD_1LE0RD_1LA0LB_0RG1RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RA1RD_1RE0LD_1RA0RB_0LG1LD_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2053_15 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD1RC_0RA0LC_1LA1RD_1RA1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD1LC_0LA0RC_1RA1LD_1LA1LG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2053_16 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LD1LB_0RA0LE_0LF---_1RD0LC_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1RD1RB_0LA0RE_0RF---_1LD0RC_0LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2053_17 : ~halts (TM_from_str "1RB0LE_1LC1RC_1RA1LD_0LE0LC_1LF0RF_1RG---_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LC_1LA1RD_0RE0RC_1RF0LF_1LG---_0RD1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2053_18 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LD1LB_1LA0RD_0LF0LA_0LA1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1RD1RB_1RA0LD_0RF0RA_0RA1RG_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2053_19 : ~halts (TM_from_str "1RB0LE_1LC1RD_1RB1LC_---1RA_1LF1LE_0LG0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1LB1RC_---1LA_1RF1RE_0RG0RF_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2053_20 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LE1RD_---0RC_1LA0LA_1LF0RG_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1RE1LD_---0LC_1RA0RA_1RF0LG_1LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2053_21 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LD0LC_0LE1RA_1RE1LF_---0RB_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_0RD0RC_0RE1LA_1LE1RF_---0LB_0LA1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2053_22 : ~halts (TM_from_str "1RB0LE_1LC1RG_0RA0LD_1RE1LF_1RC1RB_0LE0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_0LA0RD_1LE1RF_1LC1LB_0RE0RF_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2053_23 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RA_1RF1LA_1RD0LA_1LG1RG_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD0LA_1LF1RA_1LD0RA_1RG1LG_1LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2053_24 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RA_1LE1LE_1RG0LF_1RG1LC_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD1LA_1RE1RE_1LG0RF_1LG1RC_0LF1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
