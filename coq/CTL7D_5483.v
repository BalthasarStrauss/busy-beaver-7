(* CTL7D_5483.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5483) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5483_00 : ~halts (TM_from_str "1RB0LD_1LC1RA_0LF1LA_0RA1LE_0LG1LC_1RD0RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LA_0RF1RA_0LA1RE_0RG1RC_1LD0LD_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5483_01 : ~halts (TM_from_str "1RB0LD_1LC1RA_0LF1LA_0RA1LE_0LG1LC_1RD0RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LA_0RF1RA_0LA1RE_0RG1RC_1LD0LD_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5483_02 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RB1LA_0LG1LE_0LF1LC_0RB---_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0LB1RA_0RG1RE_0RF1RC_0LB---_1LF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5483_03 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RB1LA_0LG1LE_0LF1LC_1RD---_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0LB1RA_0RG1RE_0RF1RC_1LD---_1LF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5483_04 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LA0RE_0RF1LB_0LA1RG_0RE1LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RA0LE_0LF1RB_0RA1LG_0LE1RC_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5483_05 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA0RE_0RD1LB_1RB0RG_1RC1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA0LE_0LD1RB_1LB0LG_1LC1RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5483_06 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0LD_0LE0RF_1LE0LF_1LA1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_0LD0RD_0RE0LF_1RE0RF_1RA1LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5483_07 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD1RB_1LE1RB_1LA1LF_---0LG_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_0LD1LB_1RE1LB_1RA1RF_---0RG_0RG0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5483_08 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD0LE_1LA0LC_0LF1RF_0RD0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RD0RE_1RA0RC_0RF1LF_0LD0RG_---1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5483_09 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RG_0RB0LE_1LA0LD_0LD---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA1LG_0LB0RE_1RA0RD_0RD---_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5483_10 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RB_1RD1LE_1LF0LA_1LG---_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA1LB_1LD1RE_1RF0RA_1RG---_1RB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5483_11 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD1RE_0LE1LE_0RF0LA_1RA0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD1LE_0RE1RE_0LF0RA_1LA0LA_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5483_12 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA1RG_0LA0LC_1LA0RF_---0RG_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA1LG_0RA0RC_1RA0LF_---0LG_0LB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5483_13 : ~halts (TM_from_str "1RB0LE_0LC0RD_1RD1LA_1RE---_0RF0LG_1LG0RB_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LD_1LD1RA_1LE---_0LF0RG_1RG0LB_0RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5483_14 : ~halts (TM_from_str "1RB0LE_0LC0RG_1LF1LD_1LE---_0LB1LG_0RB0RC_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LG_1RF1RD_1RE---_0RB1RG_0LB0LC_1LF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5483_15 : ~halts (TM_from_str "1RB0LE_0LC1RC_0RE1LD_1RA0LF_1RD1RE_---0LG_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LC_0LE1RD_1LA0RF_1LD1LE_---0RG_0RD0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5483_16 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LA1RF_1LF0LB_0RG0LE_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LD_0RA1LF_1RF0RB_0LG0RE_0LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5483_17 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LA1RF_1LF1LD_0RG0LE_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LD_0RA1LF_1RF1RD_0LG0RE_1LB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5483_18 : ~halts (TM_from_str "1RB0LE_0RC0RE_1RD0RG_1LB0RA_0LA1LF_1LD---_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LE_1LD0LG_1RB0LA_0RA1RF_1RD---_1LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5483_19 : ~halts (TM_from_str "1RB0LE_0RC1LB_0LD1RG_1LA0RA_1LF---_0LD1LF_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RB_0RD1LG_1RA0LA_1RF---_0RD1RF_1LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5483_20 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LB1RC_0LA0LF_0RB0LG_0RB1LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1RB1LC_0RA0RF_0LB0RG_0LB1RD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5483_21 : ~halts (TM_from_str "1RB0LE_0RC1LD_1LD1RA_0LA0LD_0RF1LA_0RG---_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RD_1RD1LA_0RA0RD_0LF1RA_0LG---_1LE1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5483_22 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD0RA_0LA---_1RF1LF_1LE0LG_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD0LA_0RA---_1LF1RF_1RE0RG_1RD1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5483_23 : ~halts (TM_from_str "1RB0LE_0RC1RD_1RD1LA_1LE0RC_1LF1LC_---0LG_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1LD1RA_1RE0LC_1RF1RC_---0RG_0LG1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5483_24 : ~halts (TM_from_str "1RB0LE_1LC0RA_0RD0LB_---1LE_1LF1RA_1RE1LG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_0LD0RB_---1RE_1RF1LA_1LE1RG_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
