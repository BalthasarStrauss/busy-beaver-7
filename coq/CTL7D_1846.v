(* CTL7D_1846.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1846) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1846_00 : ~halts (TM_from_str "1RB1RF_1LC0RB_1RG0LD_1LE1LE_1RA0LB_0RC---_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LB_1LG0RD_1RE1RE_1LA0RB_0LC---_1LE0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1846_01 : ~halts (TM_from_str "1RB1RF_1LC0RB_1RG0LD_1LE1LE_1RA0LB_0RC---_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LB_1LG0RD_1RE1RE_1LA0RB_0LC---_1LE0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1846_02 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RD0LD_1RA0LE_0RA0LA_0LE0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_0LD0RD_1LA0RE_0LA0RA_0RE0LG_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1846_03 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RD0LD_1RA0LE_0RA0LA_0LE0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_0LD0RD_1LA0RE_0LA0RA_0RE0LG_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1846_04 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RD1LA_1LE0LD_0LA0LG_1LD1LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_0LD1RA_1RE0RD_0RA0RG_1RD1RE_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1846_05 : ~halts (TM_from_str "1RB1RF_1LC0RC_1LD0LD_1RE0LC_0LA0RD_1RG---_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_1RD0RD_1LE0RC_0RA0LD_1LG---_1LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1846_06 : ~halts (TM_from_str "1RB1RF_1LC0RC_1LD1LA_1RE1LC_1LB1RA_0RG0LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_1RD1RA_1LE1RC_1RB1LA_0LG0RD_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1846_07 : ~halts (TM_from_str "1RB1RF_1LC0RC_1LE0RD_1LA1LD_1RD0LG_---0LE_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_1RE0LD_1RA1RD_1LD0RG_---0RE_0LC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1846_08 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RD0LD_0LE0RF_1LB0RA_0RE0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_1LD0RD_0RE0LF_1RB0LA_0LE0RG_1LA---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1846_09 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RD0LD_0LE0RF_1LB0RA_0RE0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_1LD0RD_0RE0LF_1RB0LA_0LE0LG_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1846_10 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RD1LA_1LE0LD_0RA1LC_0RE1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_1LD1RA_1RE0RD_0LA1RC_0LE1RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1846_11 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_0LC1LF_1LF---_0RA0LG_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE0RD_0RC1RF_1RF---_0LA0RG_1LG0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1846_12 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE1LD_0LC1LC_0RA1LC_0RG0RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE1RD_0RC1RC_0LA1RC_0LG0LB_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1846_13 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE1LD_0LC1LC_0RA1LC_0RG0RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE1RD_0RC1RC_0LA1RC_0LG0LB_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1846_14 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RG0LD_1LE0RB_1RA0LE_0RE---_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_1LG0RD_1RE0LB_1LA0RE_0LE---_1LD0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1846_15 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RG0LD_1LE0RB_1RA0LE_1RA---_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LC_1LG0RD_1RE0LB_1LA0RE_1LA---_1LD0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1846_16 : ~halts (TM_from_str "1RB1RF_1LC0RD_---0LD_1RE0LE_1RF1LC_1LG0LB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_---0RD_1LE0RE_1LF1RC_1RG0RB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1846_17 : ~halts (TM_from_str "1RB1RF_1LC0RD_---1LA_0RF1LE_0LD1LE_1RA1RG_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_---1RA_0LF1RE_0RD1RE_1LA1LG_0LB1RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1846_18 : ~halts (TM_from_str "1RB1RF_1LC0RD_0LD1LC_0RE0LG_1LF---_1RA0LD_0RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_0RD1RC_0LE0RG_1RF---_1LA0RD_0LF1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1846_19 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RA0LD_1RE0LE_1LB0LD_1RB1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_0LA0RD_1LE0RE_1RB0RD_1LB1LG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1846_20 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RA0LD_1RE0LE_1LB0LE_1RB1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_0LA0RD_1LE0RE_1RB0RE_1LB1LG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1846_21 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RA0LD_1RE0LE_1LB0LF_0LB1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_0LA0RD_1LE0RE_1RB0RF_0RB1LG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1846_22 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RA0LD_1RE0LE_1LB0LF_1LE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_0LA0RD_1LE0RE_1RB0RF_1RE1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1846_23 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RA0LD_1RE0LE_1LB0RG_1RC1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_0LA0RD_1LE0RE_1RB0LG_1LC1LG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1846_24 : ~halts (TM_from_str "1RB1RF_1LC0RD_0RA0LD_1RE1LG_0LE1LB_1RB1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_0LA0RD_1LE1RG_0RE1RB_1LB1LG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
