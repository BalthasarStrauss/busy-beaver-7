(* CTL7D_6058.v — 7 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6058) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6058_00 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RF0LD_0LE0LG_1LC0LE_0RA0RF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0LF0RD_0RE0RG_1RC0RE_0LA0LF_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6058_01 : ~halts (TM_from_str "1RB1RG_1LC1LE_1LE1RD_1LB0RC_1LF0RA_0RG0LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RE_1RE1LD_1RB0LC_1RF0LA_0LG0RD_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6058_02 : ~halts (TM_from_str "1RB1RG_1RC0LB_1LD0RF_1RB1LE_0RG1LB_---1RD_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RB_1RD0LF_1LB1RE_0LG1RB_---1LD_1LD0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6058_03 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD0RA_1RC1LE_0RC0LF_1LE0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD0LA_1LC1RE_0LC0RF_1RE0RC_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6058_04 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD1RE_0RE0LD_1RA0LF_1RE1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD1LE_0LE0RD_1LA0RF_1LE1RB_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6058_05 : ~halts (TM_from_str "1RB1RG_1RC0LF_0LD1RF_1RB1LE_1LB1LD_---0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_0RD1LF_1LB1RE_1RB1RD_---0LG_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6058_06 : ~halts (TM_from_str "1RB1RG_1RC0LF_0RD0LD_1LE0RA_0LB0RB_1LB0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_0LD0RD_1RE0LA_0RB0LB_1RB0RE_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
