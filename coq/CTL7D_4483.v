(* CTL7D_4483.v — 20 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4483) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4483_00 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LA0RD_1RE1LD_---1RC_0LG1LF_1RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1RA0LD_1LE1RD_---1LC_0RG1RF_1LG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4483_01 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RD_1LE1RA_1LG0LA_1RC0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD0LD_1RE1LA_1RG0RA_1LC0RC_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4483_02 : ~halts (TM_from_str "1RB0LG_0RC1RA_1LD---_0LE0LA_1RF0LD_1RG1LD_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC1LA_1RD---_0RE0RA_1LF0RD_1LG1RD_1RA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4483_03 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD---_0LF1RE_0LB1RD_0LG1LF_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD---_0RF1LE_0RB1LD_0RG1RF_1RA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4483_04 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LD---_1RE1LD_0RB1RF_---1RA_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RD---_1LE1RD_0LB1LF_---1LA_0LF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4483_05 : ~halts (TM_from_str "1RB0RA_1LB0LC_1LD0RF_0LE1LC_1RA0RG_0RG---_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RB0RC_1RD0LF_0RE1RC_1LA0LG_0LG---_1RE0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4483_06 : ~halts (TM_from_str "1RB0RB_0RC1RE_1LD0LG_0LE---_0RA0LF_1LG0LC_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LE_1RD0RG_0RE---_0LA0RF_1RG0RC_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4483_07 : ~halts (TM_from_str "1RB0RB_0RC1RG_1LD0LF_0LD1LE_1LF0LE_0RG---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LG_1RD0RF_0RD1RE_1RF0RE_0LG---_1RA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4483_08 : ~halts (TM_from_str "1RB0RB_1LC---_1LG0LD_1RE---_0RE1RF_0LA0LC_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC---_1RG0RD_1LE---_0LE1LF_0RA0RC_0LF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4483_09 : ~halts (TM_from_str "1RB0RD_0RC0LE_1LD0LF_1LE0LD_0LF0LD_0RF1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RE_1RD0RF_1RE0RD_0RF0RD_0LF1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4483_10 : ~halts (TM_from_str "1RB0RD_1RC0RB_0LA1LE_1LD0LE_1LC0RF_---0RG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LB_0RA1RE_1RD0RE_1RC0LF_---0LG_1RA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4483_11 : ~halts (TM_from_str "1RB0RF_1LC1RD_---0LD_1RE1RA_1LF0RB_0LG1LF_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_---0RD_1LE1LA_1RF0LB_0RG1RF_0LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4483_12 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA---_0RD0RE_1LF0LC_0LF1LG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_1RA---_0LD0LE_1RF0RC_0RF1RG_1RC0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4483_13 : ~halts (TM_from_str "1RB1LC_1LA0RD_1RB---_0RD0RE_1LF0LB_0LF1LG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_1LB---_0LD0LE_1RF0RB_0RF1RG_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4483_14 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LD1LA_1RF0LE_1LD1LF_0RG1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_0RD1RA_1LF0RE_1RD1RF_0LG1LB_---0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4483_15 : ~halts (TM_from_str "1RB1LE_0LC1LF_1LC0LD_0LE1LD_1RF0RG_1RA0RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RF_1RC0RD_0RE1RD_1LF0LG_1LA0LF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4483_16 : ~halts (TM_from_str "1RB1LE_1LB1LC_1LA1LD_1RE0LE_---1RF_0RG0RF_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB1RC_1RA1RD_1LE0RE_---1LF_0LG0LF_0RC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4483_17 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RD0LD_1LB0RE_1LB0RC_1LF1LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1LD0RD_1RB0LE_1RB0LC_1RF1RA_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4483_18 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LA1LD_1LE0LC_1RF0RB_---0LB_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1RA1RD_1RE0RC_1LF0LB_---0RB_1LA1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4483_19 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RG_0LD0LE_0LF---_1LG0LB_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_1RB0LG_0RD0RE_0RF---_1RG0RB_0LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
