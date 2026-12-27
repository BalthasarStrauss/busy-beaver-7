(* CTL7D_4405.v — 3 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4405) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4405_00 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LC_0LE1LA_0RA0LG_1LD0LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD0RC_0RE1RA_0LA0RG_1RD0RB_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4405_01 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LD0LF_1LB1LF_1LC0LC_0RA1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_1RD0RF_1RB1RF_1RC0RC_0LA1LE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4405_02 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD0RC_1LE1RD_1RF0LG_---1LA_1RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_0LD0LC_1RE1LD_1LF0RG_---1RA_1LB1RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
