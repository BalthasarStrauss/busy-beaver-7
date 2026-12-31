(* CTL7D_6991.v — 11 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6991) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6991_00 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LC1LA_0RE0LA_---0RF_0RC0LC_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RC1RA_0LE0RA_---0LF_0LC0RC_0RA1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6991_01 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_0RC0LE_0LD1RF_0RG---_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_0LC0RE_0RD1LF_0LG---_---0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6991_02 : ~halts (TM_from_str "1RB1RE_1LC1LB_1LD0LB_0RE---_0RA1RF_0RB1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1RD0RB_0LE---_0LA1LF_0LB1LG_0LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6991_03 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LF0LD_1LE0LC_0RA0LA_0RC1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1RF0RD_1RE0RC_0LA0RA_0LC1LE_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6991_04 : ~halts (TM_from_str "1RB1RE_1RC1RB_1RD1LC_1LE0RF_---0LF_0RA0LG_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LB_1LD1RC_1RE0LF_---0RF_0LA0RG_0RC1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6991_05 : ~halts (TM_from_str "1RB1RF_0RC0RB_1LD1RC_1LE0LE_1RA1LE_---1RG_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LB_1RD1LC_1RE0RE_1LA1RE_---1LG_1LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6991_06 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD1LC_0RE0LF_1RA0LB_0LG0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD1RC_0LE0RF_1LA0RB_0RG0LB_---0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6991_07 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RE0LD_1LC1LD_---1LF_0RA1RB_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_1LE0RD_1RC1RD_---1RF_0LA1LB_0LE1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6991_08 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RE0LD_1LA0LD_0RB0RF_1LB1RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1LE0RD_1RA0RD_0LB0LF_1RB1LA_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6991_09 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0LB_0RE---_0RB1RF_0LF1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0RB_0LE---_0LB1LF_0RF1LG_0LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6991_10 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LB0RG_1RE0LB_1RF---_1LB0RF_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RB0LG_1LE0RB_1LF---_1RB0LF_1LA0LE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
