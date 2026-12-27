(* CTL7D_4552.v — 7 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4552) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4552_00 : ~halts (TM_from_str "1RB1RD_1RC0RA_0LD0RF_1LA1LE_0RA0LC_1RG---_0LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LA_0RD0LF_1RA1RE_0LA0RC_1LG---_0RB1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4552_01 : ~halts (TM_from_str "1RB1RE_0RC0RB_1LD0LG_0LA---_1LF0RB_0RA1LC_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LB_1RD0RG_0RA---_1RF0LB_0LA1RC_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4552_02 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LD1LC_1LE1LG_0RA---_0RG0LC_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LB_0RD1RC_1RE1RG_0LA---_0LG0RC_1LA1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4552_03 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RD0LB_1RA0RC_0LA1LE_1RG1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LD0RB_1LA0LC_0RA1RE_1LG1RD_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4552_04 : ~halts (TM_from_str "1RB1RF_1LC1RA_0LE0LD_0RB0RC_1LD0LC_0RG0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_0RE0RD_0LB0LC_1RD0RC_0LG0RB_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4552_05 : ~halts (TM_from_str "1RB1RG_1LC1LA_1LF0LD_1RE---_0RE0RB_0RG0LF_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_1RF0RD_1LE---_0LE0LB_0LG0RF_0RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4552_06 : ~halts (TM_from_str "1RB1RG_1RC1RG_1LD0RC_0LE1LD_1LF1LA_0RA---_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LG_1RD0LC_0RE1RD_1RF1RA_0LA---_0LA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
