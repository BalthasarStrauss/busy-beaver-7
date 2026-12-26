(* CTL7D_2113.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2113) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2113_00 : ~halts (TM_from_str "1RB0LF_0RC1RA_0RD1RC_1LE1RB_1LB---_0LG1LF_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_0LD1LC_1RE1LB_1RB---_0RG1RF_1RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2113_01 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD1RF_0LE---_0LG1LA_0RC0RD_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RD1LF_0RE---_0RG1RA_0LC0LD_0LA1LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2113_02 : ~halts (TM_from_str "1RB0LF_0RC1RC_1RD0RA_1LE---_0LC1LF_1LG0RG_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LC_1LD0LA_1RE---_0RC1RF_1RG0LG_0RA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2113_03 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA0RE_1LE0RB_---1LC_0LG1LA_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA0LE_1RE0LB_---1RC_0RG1RA_0LC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2113_04 : ~halts (TM_from_str "1RB0LF_0RC1RG_1RD1LF_0LE---_0RA1LF_1LA0LC_1RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1LD1RF_0RE---_0LA1RF_1RA0RC_1LG1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2113_05 : ~halts (TM_from_str "1RB0LF_1LB0RC_1RD1LC_1LE0RC_1LA1LE_1LE0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB0LC_1LD1RC_1RE0LC_1RA1RE_1RE0RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2113_06 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LE0RD_1RA1RC_---1LF_1LA0LG_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RE0LD_1LA1LC_---1RF_1RA0RG_1RF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2113_07 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RG0LD_1RE0LB_1LB1RA_1LD---_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1LG0RD_1LE0RB_1RB1LA_1RD---_0LD1LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2113_08 : ~halts (TM_from_str "1RB0LF_1LC0RD_---1LA_1RE0LD_0LC1RG_0LD1LC_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_---1RA_1LE0RD_0RC1LG_0RD1RC_1LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2113_09 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LB_0RB1RE_0RG0LA_1LB---_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RB_0LB1LE_0LG0RA_1RB---_1LB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2113_10 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LC_1RG1RE_1LC0RA_0LC1LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RC_1LG1LE_1RC0LA_0RC1RC_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2113_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA1LD_1LB1RB_1RD0RD_0LC0LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA1RD_1RB1LB_1LD0LD_0RC0RG_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2113_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LB_1LE1LG_0RA0LB_1RE0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RB_1RE1RG_0LA0RB_1LE0LE_0RF---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2113_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RC1LD_0LC1LB_1LF0LE_1RG1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LC1RD_0RC1RB_1RF0RE_1LG1LA_---0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2113_14 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LA1LC_0RG0LE_---1LA_1RG0LC_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RA1RC_0LG0RE_---1RA_1LG0RC_0LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2113_15 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RE_1LE0RF_1RE1LF_0RG0LA_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LE_1RE0LF_1LE1RF_0LG0RA_0RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2113_16 : ~halts (TM_from_str "1RB0LF_1RC0LA_0RD0RF_1LE1RE_1LA1RA_0RG0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_0LD0LF_1RE1LE_1RA1LA_0LG0RB_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2113_17 : ~halts (TM_from_str "1RB0LF_1RC0LC_0RD1RG_1LE0RE_0LF0LF_1RA0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RC_0LD1LG_1RE0LE_0RF0RF_1LA0RA_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2113_18 : ~halts (TM_from_str "1RB0LF_1RC0LC_1RD0LE_1LE1RA_1LF1LC_1LG0RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RC_1LD0RE_1RE1LA_1RF1RC_1RG0LC_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2113_19 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD0LG_1RE0RB_1LF---_1LA1LG_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD0RG_1LE0LB_1RF---_1RA1RG_1RC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2113_20 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RC_1LE0LC_1LF1LG_1LA0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LC_1RE0RC_1RF1RG_1RA0RC_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2113_21 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD1RC_1RE0RD_1LB1RG_1LA0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD1LC_1LE0LD_1RB1LG_1RA0RA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2113_22 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD1RG_0LE0RA_0LA1LF_1LA0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD1LG_0RE0LA_0RA1RF_1RA0RA_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2113_23 : ~halts (TM_from_str "1RB0LF_1RC1LB_1LD0RB_0LE1LE_1LA1LD_1LB0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_1RD0LB_0RE1RE_1RA1RD_1RB0RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2113_24 : ~halts (TM_from_str "1RB0LF_1RC1LG_0RD1RA_0RE---_1LE0LF_1RB0LB_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_0LD1LA_0LE---_1RE0RF_1LB0RB_0LF0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
