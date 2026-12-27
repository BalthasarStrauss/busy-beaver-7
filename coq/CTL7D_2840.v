(* CTL7D_2840.v — 5 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2840) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2840_00 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD0RA_0RB0LE_1LF0LE_0LD1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD0LA_0LB0RE_1RF0RE_0RD1LA_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2840_01 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD---_1LA1LE_1RB0LF_1RD0LE_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD---_1RA1RE_1LB0RF_1LD0RE_0RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2840_02 : ~halts (TM_from_str "1RB1RG_1RC0RE_1RD---_0LB1LF_1LD1RF_1RA0LD_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_1LD---_0RB1RF_1RD1LF_1LA0RD_0LE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2840_03 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RB_0LE0LD_1RF1LC_1RF0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0LB_0RE0RD_1LF1RC_1LF0LA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2840_04 : ~halts (TM_from_str "1RB1RG_1RC1RE_1LD1LC_1LA0LD_1RE0RF_1RA0LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LE_1RD1RC_1RA0RD_1LE0LF_1LA0RC_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
