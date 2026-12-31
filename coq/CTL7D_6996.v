(* CTL7D_6996.v — 6 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6996) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6996_00 : ~halts (TM_from_str "1RB1RE_0RC0RB_1RD0RF_0LA1LE_1LD---_1LA0LG_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LB_1LD0LF_0RA1RE_1RD---_1RA0RG_1RG0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6996_01 : ~halts (TM_from_str "1RB1RE_1RC1LA_1RD1LF_0RE---_1RF0RA_1LG0LG_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RA_1LD1RF_0LE---_1LF0LA_1RG0RG_0RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6996_02 : ~halts (TM_from_str "1RB1RF_1LC1RG_1LE1LD_0LC1LC_0RA1LB_1RE0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_1RE1RD_0RC1RC_0LA1RB_1LE0LA_---0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6996_03 : ~halts (TM_from_str "1RB1RG_0LC0LE_0LF1LD_1RD1LE_0RG1LB_0RG---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_0RF1RD_1LD1RE_0LG1RB_0LG---_1LA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6996_04 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RD0LB_0RB1RE_0RF1RG_---1LG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LD0RB_0LB1LE_0LF1LG_---1RG_0LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6996_05 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RD1RB_0RF0LE_1RD0LC_0RA0RD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LD1LB_0LF0RE_1LD0RC_0LA0LD_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
