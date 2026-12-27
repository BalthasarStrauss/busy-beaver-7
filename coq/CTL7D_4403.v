(* CTL7D_4403.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4403) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4403_00 : ~halts (TM_from_str "1RB---_0LC1LD_1RE1LA_1LF0LB_0RE0RD_0LF1LG_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RD_1LE1RA_1RF0RB_0LE0LD_0RF1RG_1RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4403_01 : ~halts (TM_from_str "1RB---_0RC0LD_1LD0LF_1LE1RG_0RB1LF_1LA1RC_0RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1RD0RF_1RE1LG_0LB1RF_1RA1LC_0LG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4403_02 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0LG_0LD0RE_1LF0LF_1LG0RB_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD0RG_0RD0LE_1RF0RF_1RG0LB_1RA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4403_03 : ~halts (TM_from_str "1RB---_1LC0LG_1LA0LD_1LE1RF_0RD0LC_0RB0RF_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1RA0RD_1RE1LF_0LD0RC_0LB0LF_1RG1RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4403_04 : ~halts (TM_from_str "1RB---_1LC1RD_0RD1LD_1LE0RB_1RC0LF_0LF1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0LD1RD_1RE0LB_1LC0RF_0RF1RG_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4403_05 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LD_1LA0RG_1LF0LD_0LF0RB_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RD_1RA0LG_1RF0RD_0RF0LB_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4403_06 : ~halts (TM_from_str "1RB---_1LC1RE_1LD1LC_1LA0RF_1LG0LD_0RE0LC_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RD1RC_1RA0LF_1RG0RD_0LE0RC_0RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4403_07 : ~halts (TM_from_str "1RB---_1RC0LB_1RD0LF_1RE0RA_1LC1RF_0RG1LB_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_1LD0RF_1LE0LA_1RC1LF_0LG1RB_0LG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4403_08 : ~halts (TM_from_str "1RB---_1RC0LC_0RD0RE_0RE0LC_1LF0LA_1LF0LG_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_0LD0LE_0LE0RC_1RF0RA_1RF0RG_0RA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4403_09 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RF_1RG1LE_0LA0LE_0RF0RG_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LF_1LG1RE_0RA0RE_0LF0LG_0RB1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4403_10 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0LC_1LA1RE_0RE0RF_1LG0LD_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0RC_1RA1LE_0LE0LF_1RG0RD_0RG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4403_11 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RC_0RB0LE_0LE1LF_0LA0LF_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LC_0LB0RE_0RE1RF_0RA0RF_1RD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4403_12 : ~halts (TM_from_str "1RB---_1RC1RA_1LD1RB_1LF0LE_0RB1LF_1RG0LD_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1RD1LB_1RF0RE_0LB1RF_1LG0RD_1RE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4403_13 : ~halts (TM_from_str "1RB0LA_1LC0LG_0LG0LD_1RE---_0RE1RF_1LG0RC_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0RG0RD_1LE---_0LE1LF_1RG0LC_0RC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4403_14 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LA1LD_1RE---_1RF0RF_0RF0RB_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RA1RD_1LE---_1LF0LF_0LF0LB_0RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4403_15 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LA0LD_1RE1RF_1RB1RD_0RG---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LD_1RA0RD_1LE1LF_1LB1LD_0LG---_1LC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4403_16 : ~halts (TM_from_str "1RB0LC_0LA1LG_0LD1LC_1RE---_1RF0RE_0RB0LG_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1RG_0RD1RC_1LE---_1LF0LE_0LB0RG_0LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4403_17 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1RE_1RE0LA_0RA0RF_1RG---_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LD_1RD1LE_1LE0RA_0LA0LF_1LG---_1LB1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4403_18 : ~halts (TM_from_str "1RB0LC_1LC1LF_1RG1LD_0LE1LC_1RE1LB_1LA0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RF_1LG1RD_0RE1RC_1LE1RB_1RA0LA_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4403_19 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LD1LC_1RA1RG_---0RF_0RD1RF_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_0RD1RC_1LA1LG_---0LF_0LD1LF_0RA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4403_20 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RA_1LG1LC_0LF0RC_1RA0LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1LA_1RG1RC_0RF0LC_1LA0RF_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4403_21 : ~halts (TM_from_str "1RB0LD_1RC1RC_1LA0RG_0LE1LD_1RE1LF_---1LC_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LC_1RA0LG_0RE1RD_1LE1RF_---1RC_1LF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4403_22 : ~halts (TM_from_str "1RB0LE_0RC0RB_1RD0LF_1LA1LD_0RF---_1LF0LG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1LD0RF_1RA1RD_0LF---_1RF0RG_0RD1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4403_23 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0LG_0LE---_1LF1LC_0RA1LD_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_1RD0RG_0RE---_1RF1RC_0LA1RD_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4403_24 : ~halts (TM_from_str "1RB0LF_1LC1RD_---1LD_1LA0RE_1RC1LA_0LG1LF_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_---1RD_1RA0LE_1LC1RA_0RG1RF_1LB1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
