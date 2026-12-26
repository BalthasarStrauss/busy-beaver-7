(* CTL7D_2343.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2343) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2343_00 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LA0LG_0RE0LD_1LC1RF_0RB---_1LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LA_1RA0RG_0LE0RD_1RC1LF_0LB---_1RC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2343_01 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LA0LC_0RF1LC_1RF---_1RG0LA_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RA0RC_0LF1RC_1LF---_1LG0RA_1LB0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2343_02 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0LC_0RA0LE_0RF0RF_1LB1RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD0RC_0LA0RE_0LF0LF_1RB1LE_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2343_03 : ~halts (TM_from_str "1RB1RD_1RC1LB_1LD1RA_1RE0LD_1RF---_1LG0RB_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RB_1RD1LA_1LE0RD_1LF---_1RG0LB_1LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2343_04 : ~halts (TM_from_str "1RB1RD_1RC1LC_1RD0LE_1LB1RF_0LA0LC_0LF0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RC_1LD0RE_1RB1LF_0RA0RC_0RF0LG_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2343_05 : ~halts (TM_from_str "1RB1RD_1RC1LG_1LA0RG_1RE0LE_0RC1LF_---0RB_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RG_1RA0LG_1LE0RE_0LC1RF_---0LB_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2343_06 : ~halts (TM_from_str "1RB1RD_1RC1RA_0RD---_1LE1RB_1LF1LE_0RG0LF_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LA_0LD---_1RE1LB_1RF1RE_0LG0RF_0RE1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2343_07 : ~halts (TM_from_str "1RB1RE_0LC0LD_1RG1LD_1RE0LC_0RA1RF_0RG---_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RD_1LG1RD_1LE0RC_0LA1LF_0LG---_1RB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2343_08 : ~halts (TM_from_str "1RB1RE_0LC1RA_1LD1LC_1LE0LG_1RB0RF_1LB0LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LA_1RD1RC_1RE0RG_1LB0LF_1RB0RC_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2343_09 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1LD_1RA1LG_0RF1RA_1RC0RG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC---_1RD1RD_1LA1RG_0LF1LA_1LC0LG_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2343_10 : ~halts (TM_from_str "1RB1RE_0RC0LF_1LC1RD_1RA0LE_1RB0LD_0RE1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RF_1RC1LD_1LA0RE_1LB0RD_0LE1LG_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2343_11 : ~halts (TM_from_str "1RB1RE_0RC0RA_1LD1LF_1LA0LD_1RG1LF_1LC0LC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LA_1RD1RF_1RA0RD_1LG1RF_1RC0RC_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2343_12 : ~halts (TM_from_str "1RB1RE_0RC1RA_0RD0LC_1RE---_0LF1RB_0LC1LG_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LA_0LD0RC_1LE---_0RF1LB_0RC1RG_1RF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2343_13 : ~halts (TM_from_str "1RB1RE_0RC1RC_1RD0RG_0LA1RG_1LF---_0LA0LF_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LC_1LD0LG_0RA1LG_1RF---_0RA0RF_0LD1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2343_14 : ~halts (TM_from_str "1RB1RE_0RC1RG_1RD0RD_1LE1RD_1RA0LF_0LE0LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LG_1LD0LD_1RE1LD_1LA0RF_0RE0RB_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2343_15 : ~halts (TM_from_str "1RB1RE_1LB0LC_1RD0LD_0RE0LG_1LF1RD_0LA0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB0RC_1LD0RD_0LE0RG_1RF1LD_0RA0RA_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2343_16 : ~halts (TM_from_str "1RB1RE_1LC0LE_1RA0RD_0LF0LB_1LD1RG_0RA0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RE_1LA0LD_0RF0RB_1RD1LG_0LA0RD_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2343_17 : ~halts (TM_from_str "1RB1RE_1LC0LF_0RA1LD_0LB---_1RF0RC_1LB0RG_0LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_0LA1RD_0RB---_1LF0LC_1RB0LG_0RF1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2343_18 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LG1LD_1RB0LF_1RA0LC_1LD0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RG1RD_1LB0RF_1LA0RC_1RD0RE_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2343_19 : ~halts (TM_from_str "1RB1RE_1LC0RA_0RD1LD_1LA0LC_0RF0LD_1LB0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0LD1RD_1RA0RC_0LF0RD_1RB0LG_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2343_20 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LA0LD_1LE1LG_0LB1LF_1LC0LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RA0RD_1RE1RG_0RB1RF_1RC0RC_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2343_21 : ~halts (TM_from_str "1RB1RE_1LC0RB_0LA0LD_1RC0LF_1RA0RG_1RB1LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_0RA0RD_1LC0RF_1LA0LG_1LB1RD_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2343_22 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0RE_0LG1RF_0RC---_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0LE_0RG1LF_0LC---_1RC0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2343_23 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RE1LD_0LC0RF_0RA1LD_1RG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_1LE1RD_0RC0LF_0LA1RD_1LG0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2343_24 : ~halts (TM_from_str "1RB1RE_1LC0RE_1RG1LD_1RA0LE_1RF0LC_0LG---_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_1LG1RD_1LA0RE_1LF0RC_0RG---_1LD1LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
