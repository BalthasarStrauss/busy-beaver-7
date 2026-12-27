(* CTL7D_2589.v — 10 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2589) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2589_00 : ~halts (TM_from_str "1RB1RG_1LC1RE_1RB0LD_1RC0LC_0RF0LB_1RA1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1LB0RD_1LC0RC_0LF0RB_1LA1LB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2589_01 : ~halts (TM_from_str "1RB1RG_1RC---_0RD1LC_1RE0LD_1LF0RG_0LG0LF_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_0LD1RC_1LE0RD_1RF0LG_0RG0RF_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2589_02 : ~halts (TM_from_str "1RB1RG_1RC---_1RD0LF_1LE1LA_1RA1LC_1LE0LC_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1LD0RF_1RE1RA_1LA1RC_1RE0RC_1LD0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2589_03 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD---_1RG1LE_0LD1LF_0LB1LE_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD---_1LG1RE_0RD1RF_0RB1RE_0LA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2589_04 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD1RA_1LD0LE_1LB0LF_1RF1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_0LD1LA_1RD0RE_1RB0RF_1LF1RE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2589_05 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD1RA_0LE1LE_1RF1LD_0RB0RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD1LA_0RE1RE_1LF1RD_0LB0LE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2589_06 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1LE_1RA0LC_1RF1LC_---1LE_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1RE_1LA0RC_1LF1RC_---1RE_0LF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2589_07 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD1RA_1LF0LE_1RF1LD_1RC0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LD_1RD1LA_1RF0RE_1LF1RD_1LC0RD_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2589_08 : ~halts (TM_from_str "1RB1RG_1RC1LA_1LD1RF_0RF1LE_1LD0LB_0RG0LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RA_1RD1LF_0LF1RE_1RD0RB_0LG0RD_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2589_09 : ~halts (TM_from_str "1RB1RG_1RC1RE_0LD0LA_1LF0RE_1LC0RF_1RA0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LE_0RD0RA_1RF0LE_1RC0LF_1LA0RF_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
