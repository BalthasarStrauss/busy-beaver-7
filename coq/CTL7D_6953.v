(* CTL7D_6953.v — 6 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6953) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6953_00 : ~halts (TM_from_str "1RB1RG_1LC0LC_0RF1RD_0RC1LE_1RC0LE_0LB1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_0LF1LD_0LC1RE_1LC0RE_0RB1LA_0LB---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6953_01 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RD0LB_---1RA_1LC0RF_1RA1RC_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1LD0RB_---1LA_1RC0LF_1LA1LC_0LE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6953_02 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LC0LD_1RE0LE_1RF1RC_0RG1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0RC0RD_1LE0RE_1LF1LC_0LG1RE_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6953_03 : ~halts (TM_from_str "1RB1RG_1LC1LB_1LD0LB_0RE---_0RB1RF_0LA1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1RD0RB_0LE---_0LB1LF_0RA1LG_0LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6953_04 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LD0LD_1RA0LB_0RF1LD_0LA0RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RD0RD_1LA0RB_0LF1RD_0RA0LB_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6953_05 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LE1LD_0LE0LB_0RA1LC_0LE1RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RE1RD_0RE0RB_0LA1RC_0RE1LE_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
