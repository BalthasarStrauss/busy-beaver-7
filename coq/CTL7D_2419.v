(* CTL7D_2419.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2419) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2419_00 : ~halts (TM_from_str "1RB1LF_1LC0LE_0LD1LD_1RE0LG_0RD1RA_---0LC_0LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_0RD1RD_1LE0RG_0LD1LA_---0RC_0RD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2419_01 : ~halts (TM_from_str "1RB1LF_1LC0LE_1RD0LB_1RA0RC_1LD1LB_0RB0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_1LD0RB_1LA0LC_1RD1RB_0LB0RG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2419_02 : ~halts (TM_from_str "1RB1LF_1LC0RC_1RB1RD_1RB1LE_1RA1LD_---0LG_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_1LB1LD_1LB1RE_1LA1RD_---0RG_1LC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2419_03 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RD0LB_0LA0RE_1RD1LA_0LE0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1LD0RB_0RA0LE_1LD1RA_0RE0RG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2419_04 : ~halts (TM_from_str "1RB1LF_1LC0RE_0LE0LD_0RE0LC_1LA1RE_1LG1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0RE0RD_0LE0RC_1RA1LE_1RG1RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2419_05 : ~halts (TM_from_str "1RB1LF_1LC0RE_0RB1LD_1LE1LB_1RA0LG_1RA1LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_0LB1RD_1RE1RB_1LA0RG_1LA1RC_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2419_06 : ~halts (TM_from_str "1RB1LF_1LC0RE_1RD0LC_0LB---_1LA1RE_0LA1LG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LE_1LD0RC_0RB---_1RA1LE_0RA1RG_1RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2419_07 : ~halts (TM_from_str "1RB1LF_1LC1RD_0LD1LC_1RA0LE_1LC0LF_1LG0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_0RD1RC_1LA0RE_1RC0RF_1RG0LB_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2419_08 : ~halts (TM_from_str "1RB1LF_1LC1RD_1RG1LA_0LA0RE_1LF0RC_0LA0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1LG1RA_0RA0LE_1RF0LC_0RA0RA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2419_09 : ~halts (TM_from_str "1RB1LF_1LC1RE_1LG0LD_1LA---_0RA0RA_0LE0LC_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_1RG0RD_1RA---_0LA0LA_0RE0RC_1LE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2419_10 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LA_1RE1RG_1LF0RC_0LA0LC_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0RA_1LE1LG_1RF0LC_0RA0RC_0RF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2419_11 : ~halts (TM_from_str "1RB1LF_1RC0LB_0RD1RE_1LD1LB_0RF1RA_0LB0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_0LD1LE_1RD1RB_0LF1LA_0RB0LG_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2419_12 : ~halts (TM_from_str "1RB1LF_1RC0RD_1RD0LC_1LE1RD_0LC1LA_1LG0LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_1LD0RC_1RE1LD_0RC1RA_1RG0RE_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2419_13 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0LC_1LE---_1LG1LA_1LC1RF_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1LD0RC_1RE---_1RG1RA_1RC1LF_1LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2419_14 : ~halts (TM_from_str "1RB1LF_1RC1LB_0RD0RG_0LD1RE_1LA1RD_---1LG_0LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RB_0LD0LG_0RD1LE_1RA1LD_---1RG_0RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2419_15 : ~halts (TM_from_str "1RB1LF_1RC1LC_1LD0LB_1LE1LC_1RA0RA_0RG1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RC_1RD0RB_1RE1RC_1LA0LA_0LG1LE_---1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2419_16 : ~halts (TM_from_str "1RB1LF_1RC1LD_1RD0LG_1RE0RA_1RF1LE_0LB1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RD_1LD0RG_1LE0LA_1LF1RE_0RB1RG_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2419_17 : ~halts (TM_from_str "1RB1LF_1RC1RA_1LD0RB_0LG0LE_1LA1RC_1RD0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LA_1RD0LB_0RG0RE_1RA1LC_1LD0RC_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2419_18 : ~halts (TM_from_str "1RB1LF_1RC1RB_1RD1RG_1RE0LD_1LA1LC_1LD0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LB_1LD1LG_1LE0RD_1RA1RC_1RD0LA_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2419_19 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0LG_1LB1LE_1LF1LE_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0RG_1RB1RE_1RF1RE_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2419_20 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LD0RA_1LE0LC_1RB0RF_1RG1LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LD_1RD0LA_1RE0RC_1LB0LF_1LG1RC_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2419_21 : ~halts (TM_from_str "1RB1LG_0LC---_0RC1LD_1RE0LA_1RF0RE_1LF0LA_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC---_0LC1RD_1LE0RA_1LF0LE_1RF0RA_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2419_22 : ~halts (TM_from_str "1RB1LG_0RC---_1LD0LG_1RE0LC_---1RF_0RG0RB_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC---_1RD0RG_1LE0RC_---1LF_0LG0LB_1LC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2419_23 : ~halts (TM_from_str "1RB1LG_0RC0LD_1RD1RF_0RE0LC_0RF---_1RG1RB_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RD_1LD1LF_0LE0RC_0LF---_1LG1LB_0RA1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2419_24 : ~halts (TM_from_str "1RB1LG_0RC0RB_1LD0RA_0LE---_1LF0LB_0LG0LC_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LB_1RD0LA_0RE---_1RF0RB_0RG0RC_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
