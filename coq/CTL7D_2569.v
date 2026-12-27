(* CTL7D_2569.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2569) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2569_00 : ~halts (TM_from_str "1RB0RC_1LC1RC_1RE0LD_1RA0LC_0RF1RB_1RG---_1LG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LC_1LE0RD_1LA0RC_0LF1LB_1LG---_1RG1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2569_01 : ~halts (TM_from_str "1RB0RC_1LC1RE_1RG0LD_1RA0LC_0RF---_0RD0LF_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_1LG0RD_1LA0RC_0LF---_0LD0RF_1RC1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2569_02 : ~halts (TM_from_str "1RB0RC_1RC---_0RD1RC_1LE1LG_1LF0LD_0RC1LE_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_0LD1LC_1RE1RG_1RF0RD_0LC1RE_1RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2569_03 : ~halts (TM_from_str "1RB0RC_1RC0LA_1LD0RE_0LB0LA_1RF0RD_0LB1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RA_1RD0LE_0RB0RA_1LF0LD_0RB1LG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2569_04 : ~halts (TM_from_str "1RB0RC_1RC0RA_0RD0LG_1LE1RE_0LF---_1RA1LA_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LA_0LD0RG_1RE1LE_0RF---_1LA1RA_0RC1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2569_05 : ~halts (TM_from_str "1RB0RC_1RC1RA_1LD1RF_1RA0LE_1LG1LD_0RB---_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LA_1RD1LF_1LA0RE_1RG1RD_0LB---_0RD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2569_06 : ~halts (TM_from_str "1RB0RD_0LB0LC_1LD0LG_0LE1LD_1RF0LF_1RC1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RB0RC_1RD0RG_0RE1RD_1LF0RF_1LC1RA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2569_07 : ~halts (TM_from_str "1RB0RD_0LB1LC_0LD0RD_1RE0LE_1RF1LG_1LB0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RB1RC_0RD0LD_1LE0RE_1LF1RG_1RB0RA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2569_08 : ~halts (TM_from_str "1RB0RD_0LC0LB_0RG1LD_1RE1LC_1RA1LF_1RD0LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RB_0LG1RD_1LE1RC_1LA1RF_1LD0RF_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2569_09 : ~halts (TM_from_str "1RB0RD_0LC0RA_1LD1RC_1RB0LE_1LC1LF_0LG1LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LA_1RD1LC_1LB0RE_1RC1RF_0RG1RE_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2569_10 : ~halts (TM_from_str "1RB0RD_0LC1RB_1LD1LC_1RE0LB_0LB0RF_1RG1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LB_1RD1RC_1LE0RB_0RB0LF_1LG1LA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2569_11 : ~halts (TM_from_str "1RB0RD_0LC1RF_0RA1LD_1RC0LE_0LD1LD_1RG---_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LF_0LA1RD_1LC0RE_0RD1RD_1LG---_1RD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2569_12 : ~halts (TM_from_str "1RB0RD_1LB1LC_1LD0LD_1RA0RE_1LF1RA_1LG---_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RB1RC_1RD0RD_1LA0LE_1RF1LA_1RG---_0RC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2569_13 : ~halts (TM_from_str "1RB0RD_1LC---_1RD1RA_1LE1RC_1RF1LF_0LG1LE_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1LD1LA_1RE1LC_1LF1RF_0RG1RE_1RC0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2569_14 : ~halts (TM_from_str "1RB0RD_1LC---_1RF0LD_1LE1LC_1LC1RD_0RE0RG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1LF0RD_1RE1RC_1RC1LD_0LE0LG_1LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2569_15 : ~halts (TM_from_str "1RB0RD_1LC0LF_1LA0LD_1RE0LE_0RB1LF_0RG1RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RF_1RA0RD_1LE0RE_0LB1RF_0LG1LB_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2569_16 : ~halts (TM_from_str "1RB0RD_1LC0RB_1LE1LD_1LC1RA_1LF0LC_1RA1LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LB_1RE1RD_1RC1LA_1RF0RC_1LA1RG_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2569_17 : ~halts (TM_from_str "1RB0RD_1LC0RC_0RD1LA_1LE1RD_0LA1LF_---1LG_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_0LD1RA_1RE1LD_0RA1RF_---1RG_0RE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2569_18 : ~halts (TM_from_str "1RB0RD_1LC0RC_1LG1LD_1RE0LC_0RF0RA_0LC---_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_1RG1RD_1LE0RC_0LF0LA_0RC---_1RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2569_19 : ~halts (TM_from_str "1RB0RD_1LC0RE_1RA1LB_0RC0LD_0RB0RF_---1LG_0LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1LA1RB_0LC0RD_0LB0LF_---1RG_0RG1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2569_20 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LD1LB_0RE0LC_1LC1RF_1RA0RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_1RD1RB_0LE0RC_1RC1LF_1LA0LE_---0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2569_21 : ~halts (TM_from_str "1RB0RD_1LC1LA_---1LD_1LE1RG_0LF0LE_1RF1LC_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RA_---1RD_1RE1LG_0RF0RE_1LF1RC_0RG1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2569_22 : ~halts (TM_from_str "1RB0RD_1LC1LC_1LA0LD_1RE0LE_0RF1LG_1LC1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RC_1RA0RD_1LE0RE_0LF1RG_1RC1LE_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2569_23 : ~halts (TM_from_str "1RB0RD_1LC1LF_0RB1RA_0RE0LG_1RC---_0LD1LB_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_0LB1LA_0LE0RG_1LC---_0RD1RB_1LC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2569_24 : ~halts (TM_from_str "1RB0RD_1LC1RC_1LD1RA_0LD0LE_1LF1LE_1LA0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LC_1RD1LA_0RD0RE_1RF1RE_1RA0RG_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
