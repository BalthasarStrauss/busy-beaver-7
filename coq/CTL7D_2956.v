(* CTL7D_2956.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2956) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2956_00 : ~halts (TM_from_str "1RB0LC_0RC0RG_1RD0LD_1RE1LA_1LF1LB_1RD1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LG_1LD0RD_1LE1RA_1RF1RB_1LD1RF_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2956_01 : ~halts (TM_from_str "1RB0LC_0RC1LG_0LD1RF_1LE1LD_0LF0LB_0RA1RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RG_0RD1LF_1RE1RD_0RF0RB_0LA1LC_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2956_02 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LD_0RE1LA_1LF1RD_1LG1LC_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RD_0LE1RA_1RF1LD_1RG1RC_0LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2956_03 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LE_1LC0RG_1LF0LC_1LC1LF_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RE_1RC0LG_1RF0RC_1RC1RF_1LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2956_04 : ~halts (TM_from_str "1RB0LC_1LA0LA_1LD1RF_1LE0LG_0RC1RF_1LB1RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RA_1RD1LF_1RE0RG_0LC1LF_1RB1LE_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2956_05 : ~halts (TM_from_str "1RB0LC_1LA0LD_0LB0LA_0RD1RE_0RF---_1RG0LG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_0RB0RA_0LD1LE_0LF---_1LG0RG_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2956_06 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LA1LD_0RF1RE_1RD1RG_1RB0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_1RA1RD_0LF1LE_1LD1LG_1LB0RE_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2956_07 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LD0RF_0LE0RC_1RA0LG_1LB0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_0RD0LF_0RE0LC_1LA0RG_1RB0RD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2956_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RC0LD_0LA1LB_1RF1RE_1RB0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1LC0RD_0RA1RB_1LF1LE_1LB0LG_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2956_09 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD0LA_0RE0LE_1LF---_1LA0RF_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_0RD0RA_0LE0RE_1RF---_1RA0LF_1LB0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2956_10 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LF_1RD1RE_0RA0RG_1LC0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA0RF_1LD1LE_0LA0LG_1RC0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2956_11 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA1LC_0LD1RE_0RF1RB_---1RG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA1RC_0RD1LE_0LF1LB_---1LG_1LA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2956_12 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LA_1RA1RD_0RF0RG_0RA1RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD1RA_1LA1LD_0LF0LG_0LA1LC_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2956_13 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD0LA_0RE1RF_1LC1RD_1RB1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_1RD0RA_0LE1LF_1RC1LD_1LB1RE_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2956_14 : ~halts (TM_from_str "1RB0LC_1LC0LA_0RD1LB_1RE1RD_0RA1LF_---0LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RA_0LD1RB_1LE1LD_0LA1RF_---0RG_1RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2956_15 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LD1LC_0RE0LF_0LB1RE_0LG0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1RD1RC_0LE0RF_0RB1LE_0RG0RA_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2956_16 : ~halts (TM_from_str "1RB0LC_1LC0RA_1RG0LD_1LE1RF_0LF0LB_1LA---_1RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1LG0RD_1RE1LF_0RF0RB_1RA---_1LG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2956_17 : ~halts (TM_from_str "1RB0LC_1LC0RB_0RA0LD_1LE0LG_0LF0RD_1LA1LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LB_0LA0RD_1RE0RG_0RF0LD_1RA1RG_1RD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2956_18 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA1LB_0RF0RE_0RG1RB_1LB1LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA1RB_0LF0LE_0LG1LB_1RB1RA_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2956_19 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA1LD_0LB0LG_0RF0RC_1RA0RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RA1RD_0RB0RG_0LF0LC_1LA0LF_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2956_20 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RE1LD_0LC1LC_0RA0LC_1RG0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1LE1RD_0RC1RC_0LA0RC_1LG0RE_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2956_21 : ~halts (TM_from_str "1RB0LC_1LC0RG_0RE1LD_0LC0LA_1LB1RF_1RD1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_0LE1RD_0RC0RA_1RB1LF_1LD1LB_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2956_22 : ~halts (TM_from_str "1RB0LC_1LC1RD_0LA0RB_1RE0LD_0RB1RF_0RG---_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_0RA0LB_1LE0RD_0LB1LF_0LG---_1LD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2956_23 : ~halts (TM_from_str "1RB0LC_1LC1RD_0LA1LD_1RE1LC_1LB1RF_1RG0RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_0RA1RD_1LE1RC_1RB1LF_1LG0LB_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2956_24 : ~halts (TM_from_str "1RB0LC_1LC1RE_0LF0LD_0RE1LG_0RB1RE_0LA1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_0RF0RD_0LE1RG_0LB1LE_0RA1RF_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
