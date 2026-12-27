(* CTL7D_5534.v — 16 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5534) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5534_00 : ~halts (TM_from_str "1RB1RG_0RC0RA_1RD0LD_1LE0LB_1LF1RE_1LC0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1LD0RD_1RE0RB_1RF1LE_1RC0RF_1LC---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5534_01 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LD1LA_0LC0LA_0RF---_0RG0LD_0RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_1RD1RA_0RC0RA_0LF---_0LG0RD_0LB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5534_02 : ~halts (TM_from_str "1RB1RG_0RC0RF_0LD1RG_1LE1RE_1LA0LE_1LB---_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_0RD1LG_1RE1LE_1RA0RE_1RB---_0LB1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5534_03 : ~halts (TM_from_str "1RB1RG_0RC1LB_1RD0LB_0RE1RC_1LF1RA_0LF1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RB_1LD0RB_0LE1LC_1RF1LA_0RF1RA_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5534_04 : ~halts (TM_from_str "1RB1RG_1LC0LB_0RG1LD_1RE1LB_1RA1RF_0RD1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_0LG1RD_1LE1RB_1LA1LF_0LD1LF_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5534_05 : ~halts (TM_from_str "1RB1RG_1LC0LC_0LD1LC_0RE1LD_0RF1RG_---1RE_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_0RD1RC_0LE1RD_0LF1LG_---1LE_1LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5534_06 : ~halts (TM_from_str "1RB1RG_1LC0LE_1LE0RD_0RF0RB_0LD1LD_1RA0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1RE0LD_0LF0LB_0RD1RD_1LA0LA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5534_07 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LF0LD_1LE---_0LC1LD_1RB0RA_0LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RF0RD_1RE---_0RC1RD_1LB0LA_0RB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5534_08 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RA0LD_1LE0RF_0LC0LE_0RB1RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1LA0RD_1RE0LF_0RC0RE_0LB1LE_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5534_09 : ~halts (TM_from_str "1RB1RG_1LC0RD_0RF0LD_0LE---_1LF0LB_0LB0RA_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0LF0RD_0RE---_1RF0RB_0RB0LA_0LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5534_10 : ~halts (TM_from_str "1RB1RG_1LC1RD_0RB0LC_1RA0RE_1LF1RE_0LD0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_0LB0RC_1LA0LE_1RF1LE_0RD0RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5534_11 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LF0LD_0RA1LC_1LD1RA_0LE0RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RF0RD_0LA1RC_1RD1LA_0RE0LC_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5534_12 : ~halts (TM_from_str "1RB1RG_1LC1RF_1RE0LD_0LB0RC_0RA0RF_0LC1LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1LE0RD_0RB0LC_0LA0LF_0RC1RE_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5534_13 : ~halts (TM_from_str "1RB1RG_1RC0LB_0RD1LF_0LE1RF_1LB0RC_0RE1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_0LD1RF_0RE1LF_1RB0LC_0LE1LA_1RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5534_14 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD0RE_1LF1LC_---1LC_0RB0LD_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD0LE_1RF1RC_---1RC_0LB0RD_0LD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5534_15 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD1RF_0RB0LE_0LA0LC_0RG1RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LD_1RD1LF_0LB0RE_0RA0RC_0LG1LC_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
