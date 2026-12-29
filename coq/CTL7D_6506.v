(* CTL7D_6506.v — 7 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6506) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6506_00 : ~halts (TM_from_str "1RB1RG_0LC0RA_---1RD_1LE0LB_1LF1LD_1RA0LA_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LA_---1LD_1RE0RB_1RF1RD_1LA0RA_1RC1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6506_01 : ~halts (TM_from_str "1RB1RG_0LC1RC_0RF0LD_1RE0LC_0LB0RA_1LG---_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LC_0LF0RD_1LE0RC_0RB0LA_1RG---_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6506_02 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD1RD_1LB0RA_1LF0LC_0RD1LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD1LD_1RB0LA_1RF0RC_0LD1RD_0RD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6506_03 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD1LA_1LE1LD_1RF0LD_0RG1RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1LD1RA_1RE1RD_1LF0RD_0LG1LC_---0LC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6506_04 : ~halts (TM_from_str "1RB1RG_1LC0RC_1RF1LD_0LE1RE_0RA0LC_0RB0RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1LF1RD_0RE1LE_0LA0RC_0LB0LD_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6506_05 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LD1RD_0LE0RC_1RA0LD_1RA---_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1RD1LD_0RE0LC_1LA0RD_1LA---_1LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6506_06 : ~halts (TM_from_str "1RB1RG_1RC1LB_1RD0RF_1LE1RF_0RA0LD_0LE0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RB_1LD0LF_1RE1LF_0LA0RD_0RE0LE_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
