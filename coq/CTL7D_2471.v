(* CTL7D_2471.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2471) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2471_00 : ~halts (TM_from_str "1RB0RD_0LC1LA_1LD1LB_1RE0LF_0RA0RE_0LG---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RA_1RD1RB_1LE0RF_0LA0LE_0RG---_0RA0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2471_01 : ~halts (TM_from_str "1RB0RD_0LC1RB_1LD1LC_1RE0LB_0LF0RF_0RG1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LB_1RD1RC_1LE0RB_0RF0LF_0LG1LA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2471_02 : ~halts (TM_from_str "1RB0RD_0LC1RF_0LD1LC_1RE0LD_1RA0LA_1RG0RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1LF_0RD1RC_1LE0RD_1LA0RA_1LG0LC_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2471_03 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_0RF0RG_1LD1RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_0LF0LG_1RD1LC_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2471_04 : ~halts (TM_from_str "1RB0RD_1LC0RF_0RA0LD_1LE0RD_0LC0LB_0RC1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0LA0RD_1RE0LD_0RC0RB_0LC1LG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2471_05 : ~halts (TM_from_str "1RB0RD_1LC0RF_0RD1RA_1LE1RC_1LB1LG_---1LD_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0LD1LA_1RE1LC_1RB1RG_---1RD_0RE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2471_06 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RD0RD_0LE1LD_1RF0LF_0RB1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_1LD0LD_0RE1RD_1LF0RF_0LB1RA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2471_07 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_0RF1RG_1RD0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1LA0RC_0LF1LG_1LD0LA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2471_08 : ~halts (TM_from_str "1RB0RD_1RC0RA_1LA1RF_1RB1LE_0LE1LC_0RE0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_1RA1LF_1LB1RE_0RE1RC_0LE0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2471_09 : ~halts (TM_from_str "1RB0RD_1RC0RB_1LD1RF_1RA0LE_1LD0LD_1RG---_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LB_1RD1LF_1LA0RE_1RD0RD_1LG---_1LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2471_10 : ~halts (TM_from_str "1RB0RD_1RC0RC_0LD1LC_1RF0LE_1LG1LB_1RA---_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LC_0RD1RC_1LF0RE_1RG1RB_1LA---_1LB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2471_11 : ~halts (TM_from_str "1RB0RD_1RC1RG_0LA0RA_1LE0LA_1LF1RF_1LC0LE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_0RA0LA_1RE0RA_1RF1LF_1RC0RE_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2471_12 : ~halts (TM_from_str "1RB0RE_0LC0LG_1LE0RD_1LB0RA_1LF0LB_1RG0RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RG_1RE0LD_1RB0LA_1RF0RB_1LG0LC_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2471_13 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA1RF_0RD0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA1LF_0LD0LG_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2471_14 : ~halts (TM_from_str "1RB0RE_0LC0RG_1RA0RD_1LE0LE_0LF---_0RB1LC_1RC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_1LA0LD_1RE0RE_0RF---_0LB1RC_1LC1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2471_15 : ~halts (TM_from_str "1RB0RE_0LC1LD_1LA1LA_---0LE_1RF0LF_0RG1LD_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1RD_1RA1RA_---0RE_1LF0RF_0LG1RD_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2471_16 : ~halts (TM_from_str "1RB0RE_0LC1RC_1RA1LD_1LE0LF_1RB1LG_---1LC_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LC_1LA1RD_1RE0RF_1LB1RG_---1RC_0RD0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2471_17 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD1LC_0LE0RF_0LA0LF_1LE0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD1RC_0RE0LF_0RA0RF_1RE0RG_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2471_18 : ~halts (TM_from_str "1RB0RE_0RC0RD_0LD0LG_1LE1RD_1RF1LF_0LC0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LD_0RD0RG_1RE1LD_1LF1RF_0RC0LA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2471_19 : ~halts (TM_from_str "1RB0RE_0RC1RA_0LD1LD_1LE1LC_0RG1RF_1RB0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LA_0RD1RD_1RE1RC_0LG1LF_1LB0RC_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2471_20 : ~halts (TM_from_str "1RB0RE_1LC---_0LD1LC_0RE1RG_1RE0RF_1RA0RG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0RD1RC_0LE1LG_1LE0LF_1LA0LG_1RG0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2471_21 : ~halts (TM_from_str "1RB0RE_1LC---_0RD1LC_1LF1RA_1RC0LE_1LG0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0LD1RC_1RF1LA_1LC0RE_1RG0RG_1LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2471_22 : ~halts (TM_from_str "1RB0RE_1LC---_1LE1RD_0RC1LA_1LF1LF_0LG0RG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1RE1LD_0LC1RA_1RF1RF_0RG0LG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2471_23 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0RD_1RG0LE_1LF1LD_1LD0LE_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1LA0LD_1LG0RE_1RF1RD_1RD0RE_0RE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2471_24 : ~halts (TM_from_str "1RB0RE_1LC0LE_1RD0LB_0RF1RE_0LC1RG_0RA0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_1LD0RB_0LF1LE_0RC1LG_0LA0RF_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
