(* CTL7D_6568.v — 18 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6568) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6568_00 : ~halts (TM_from_str "1RB1LF_1LB1RC_0RB1RD_0RE0LA_1LF0RG_1LC0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB1LC_0LB1LD_0LE0RA_1RF0LG_1RC0RG_1RC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6568_01 : ~halts (TM_from_str "1RB1LG_1LC0RG_1RD0LC_0RE0RB_0LB1RF_1RA---_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LG_1LD0RC_0LE0LB_0RB1LF_1LA---_1LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6568_02 : ~halts (TM_from_str "1RB1LG_1RC0LD_1LD1RF_0LA1LE_0LA1LB_1RA1RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RD_1RD1LF_0RA1RE_0RA1RB_1LA1LC_---0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6568_03 : ~halts (TM_from_str "1RB1LG_1RC0RC_1RD---_1RE0LF_1LF0RE_1RD1LA_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LC_1LD---_1LE0RF_1RF0LE_1LD1RA_0RF0RE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6568_04 : ~halts (TM_from_str "1RB1RA_1LC0LF_0LE0LD_0LB1LC_0RA0LG_1RA1RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_0RE0RD_0RB1RC_0LA0RG_1LA1LE_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6568_05 : ~halts (TM_from_str "1RB1RA_1LC0RA_---0LD_1LE0LA_1LF0RC_0RB1LG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_---0RD_1RE0RA_1RF0LC_0LB1RG_0RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6568_06 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA1LD_1LE1LG_0LC0RC_0RA0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0LA1RD_1RE1RG_0RC0LC_0LA0RF_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6568_07 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0LG_0LE1LG_0LF1LE_0RG1RD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0RG_0RE1RG_0RF1RE_0LG1LD_0LA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6568_08 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0LG_0LE1RG_0RF1LE_0RA1LD_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0RG_0RE1LG_0LF1RE_0LA1RD_0RF1LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6568_09 : ~halts (TM_from_str "1RB1RD_1LC1LE_0LE0LD_1LB1RF_1RA1LB_0RG0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RE_0RE0RD_1RB1LF_1LA1RB_0LG0LA_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6568_10 : ~halts (TM_from_str "1RB1RE_0RC0RA_1RD0LD_1LC1LB_1RF---_1RG0RC_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LA_1LD0RD_1RC1RB_1LF---_1LG0LC_1RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6568_11 : ~halts (TM_from_str "1RB1RE_0RC1RE_1LD0LG_0LE---_0RA0LF_1LA0LC_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC1LE_1RD0RG_0RE---_0LA0RF_1RA0RC_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6568_12 : ~halts (TM_from_str "1RB1RE_1LC0LE_0RG1LD_0RD1RA_1LF1RF_1LB0RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RE_0LG1RD_0LD1LA_1RF1LF_1RB0LC_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6568_13 : ~halts (TM_from_str "1RB1RF_0RC0RG_1RD0RD_1LE0LF_0RA1LF_1LD1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LG_1LD0LD_1RE0RF_0LA1RF_1RD1LB_---0RB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6568_14 : ~halts (TM_from_str "1RB1RF_1LC0RA_0RG0LD_0LE0RA_1RA1LE_1RA0RC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0LG0RD_0RE0LA_1LA1RE_1LA0LC_0RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6568_15 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD1RA_0RA0LE_0RF0LD_1LB---_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD1LA_0LA0RE_0LF0RD_1RB---_0LB0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6568_16 : ~halts (TM_from_str "1RB1RG_1LC0LD_---0RB_1LE0RF_1LA0LE_1RA0RB_0RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_---0LB_1RE0LF_1RA0RE_1LA0LB_0LD1RF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6568_17 : ~halts (TM_from_str "1RB1RG_1LC0RA_1RF0LD_0LE0RF_1RA1LE_1RB---_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1LF0RD_0RE0LF_1LA1RE_1LB---_1LA0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
