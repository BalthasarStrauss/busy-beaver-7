(* CTL7D_5126.v — 3 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5126) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5126_00 : ~halts (TM_from_str "1RB1RG_1RC1LB_1LD1LC_1LE0LB_0LF---_0RG1RA_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RB_1RD1RC_1RE0RB_0RF---_0LG1LA_1LA0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5126_01 : ~halts (TM_from_str "1RB1RG_1RC1RD_0LB1RB_1RE0LE_1LF0LA_1LD0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LD_0RB1LB_1LE0RE_1RF0RA_1RD0RF_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5126_02 : ~halts (TM_from_str "1RB1RG_1RC1RF_1LD1LE_0RA1LC_0LD0LA_---1RD_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_1RD1RE_0LA1RC_0RD0RA_---1LD_0LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
