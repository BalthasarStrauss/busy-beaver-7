(* CTL7D_6145.v — 7 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6145) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6145_00 : ~halts (TM_from_str "1RB1RE_0LC0RF_0LE1LD_1RA1LE_1LB0RD_1RG0RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0LF_0RE1RD_1LA1RE_1RB0LD_1LG0LF_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6145_01 : ~halts (TM_from_str "1RB1RE_1LC1LB_0RD0LC_1RA0RG_0RF0LG_0LD0LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0LD0RC_1LA0LG_0LF0RG_0RD0RB_---1LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6145_02 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LE1RD_1LB0RD_1LF0RA_0LB0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RE1LD_1RB0LD_1RF0LA_0RB0RG_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6145_03 : ~halts (TM_from_str "1RB1RF_0LC0LD_---1LA_1LF1LE_1RC0LB_0RF1RG_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RD_---1RA_1RF1RE_1LC0RB_0LF1LG_1RC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6145_04 : ~halts (TM_from_str "1RB1RF_0RC1LB_1RD0RA_1LE0LD_1RB1LC_1RG1RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RB_1LD0LA_1RE0RD_1LB1RC_1LG1LE_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6145_05 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LE0LD_0LC1RA_0RD0LG_1RG---_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RE0RD_0RC1LA_0LD0RG_1LG---_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6145_06 : ~halts (TM_from_str "1RB1RG_1RC0LD_1LD0RF_0LA0LE_0LF1LC_1LF0RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1RD0LF_0RA0RE_0RF1RC_1RF0LB_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
