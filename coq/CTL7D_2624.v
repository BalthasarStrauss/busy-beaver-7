(* CTL7D_2624.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2624) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2624_00 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD0LD_1RE0LC_1RB0RD_1RA1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1RD0RD_1LE0RC_1LB0LD_1LA1LG_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2624_01 : ~halts (TM_from_str "1RB1RE_1LC1LB_0RA1RD_1LG0LB_---0RF_1LA0RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0LA1LD_1RG0RB_---0LF_1RA0LG_0LC1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2624_02 : ~halts (TM_from_str "1RB1RE_1LC1LB_1RD0LB_0RG1RE_0LE1RF_0RA1RD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1LD0RB_0LG1LE_0RE1LF_0LA1LD_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2624_03 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RA0LD_1LB0LB_0RC0RE_---0LG_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_1LA0RD_1RB0RB_0LC0LE_---0RG_1LG0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2624_04 : ~halts (TM_from_str "1RB1RE_1LC1LF_1RD1RC_1LE0RA_0RE0LB_0LG0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RF_1LD1LC_1RE0LA_0LE0RB_0RG0RE_---1LA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2624_05 : ~halts (TM_from_str "1RB1RE_1LC1LG_1RA0LD_1LB0LB_0RC0RF_1RF0LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RG_1LA0RD_1RB0RB_0LC0LF_1LF0RC_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2624_06 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LF1LD_1RA1LC_0RA1RF_0RD0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_0RF1RD_1LA1RC_0LA1LF_0LD0RG_---0RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2624_07 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LD0LC_1RA0LD_0LF1RF_1RG0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RD0RC_1LA0RD_0RF1LF_1LG0LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2624_08 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD0RG_1RB1LE_1LG0LF_1LC1LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD0LG_1LB1RE_1RG0RF_1RC1RA_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2624_09 : ~halts (TM_from_str "1RB1RE_1RC0RA_1LD1RD_1RF0LE_1RA1RC_1LG---_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_1RD1LD_1LF0RE_1LA1LC_1RG---_1RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2624_10 : ~halts (TM_from_str "1RB1RE_1RC1LA_1RD0LF_0RE0RG_1RF0LA_1LB1LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RA_1LD0RF_0LE0LG_1LF0RA_1RB1RC_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2624_11 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LB0RD_1RA0LE_0LB0RF_1RG---_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_1RB0LD_1LA0RE_0RB0LF_1LG---_---0LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2624_12 : ~halts (TM_from_str "1RB1RF_0LC---_1RA1RD_1LE0RA_0LE1LF_1LG0RC_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1LA1LD_1RE0LA_0RE1RF_1RG0LC_1RC1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2624_13 : ~halts (TM_from_str "1RB1RF_0LC0LB_1LD0RD_1RE0LD_1LB0RA_0RG1LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RB_1RD0LD_1LE0RD_1RB0LA_0LG1RC_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2624_14 : ~halts (TM_from_str "1RB1RF_0LC0LE_1LE1LD_0LC1LC_1LF0RC_1RG0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RE_1RE1RD_0RC1RC_1RF0LC_1LG0RG_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2624_15 : ~halts (TM_from_str "1RB1RF_0LC0RA_1RA1LD_1LE0LC_1LA1LG_---1RD_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LA_1LA1RD_1RE0RC_1RA1RG_---1LD_1LF0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2624_16 : ~halts (TM_from_str "1RB1RF_0LC0RC_1RE1LD_1LB0LD_1RF---_1RG0RG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LC_1LE1RD_1RB0RD_1LF---_1LG0LG_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2624_17 : ~halts (TM_from_str "1RB1RF_0LC0RD_1LA0LB_1RE0LE_1RC1LG_0LD1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LD_1RA0RB_1LE0RE_1LC1RG_0RD1RF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2624_18 : ~halts (TM_from_str "1RB1RF_0LC0RD_1LE1LD_1LB0LG_1RA0LA_0RA0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LD_1RE1RD_1RB0RG_1LA0RA_0LA0LE_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2624_19 : ~halts (TM_from_str "1RB1RF_0LC1RA_0RD1LD_0LE1LE_0RA0LD_0RB0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LA_0LD1RD_0RE1RE_0LA0RD_0LB0LG_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2624_20 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RE_1LB0LG_---0RA_1RA1RG_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD1LE_1RB0RG_---0LA_1LA1LG_0RA1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2624_21 : ~halts (TM_from_str "1RB1RF_0RC0RE_0RD1RB_0LE---_1RF0LA_1LA1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LE_0LD1LB_0RE---_1LF0RA_1RA1RG_0RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2624_22 : ~halts (TM_from_str "1RB1RF_1LC---_0LD0LC_1RE1LG_1LF0RA_0RG1RG_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0RD0RC_1LE1RG_1RF0LA_0LG1LG_1RC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2624_23 : ~halts (TM_from_str "1RB1RF_1LC0LA_0LD0LC_1RD1LE_---0LA_0RG0LG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0RD0RC_1LD1RE_---0RA_0LG0RG_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2624_24 : ~halts (TM_from_str "1RB1RF_1LC0LA_0RA0LD_1LE---_0LC0LB_0RG0LF_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RA_0LA0RD_1RE---_0RC0RB_0LG0RF_0LC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
