(* CTL7D_5159.v — 3 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5159) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5159_00 : ~halts (TM_from_str "1RB1RG_1LC1LG_1RE1LD_1LB0LD_0RF1RE_0RA---_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_1LE1RD_1RB0RD_0LF1LE_0LA---_1LC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5159_01 : ~halts (TM_from_str "1RB1RG_1LC1RB_1LD0LB_1RE---_0RA1RF_0RE1RE_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LB_1RD0RB_1LE---_0LA1LF_0LE1LE_1LE0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5159_02 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RF_1LE1LE_1RA1LF_1LE0LD_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD0LF_1RE1RE_1LA1RF_1RE0RD_0LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
