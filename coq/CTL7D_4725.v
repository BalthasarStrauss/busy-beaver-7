(* CTL7D_4725.v — 2 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4725) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4725_00 : ~halts (TM_from_str "1RB1RG_1LC1RD_0RB0LC_1RE1RB_1LF1LE_1RA1RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_0LB0RC_1LE1LB_1RF1RE_1LA1LD_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4725_01 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD1RA_1RE0LD_1LF0RC_1LD0LF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD1LA_1LE0RD_1RF0LC_1RD0RF_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
