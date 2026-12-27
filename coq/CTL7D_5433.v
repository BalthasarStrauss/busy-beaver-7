(* CTL7D_5433.v — 2 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5433) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5433_00 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LD0LD_1LE0RC_1RF1LC_---1RA_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LD_1RD0RD_1RE0LC_1LF1RC_---1LA_0RE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5433_01 : ~halts (TM_from_str "1RB1RG_1RC1RF_0LD0LB_0RA1LE_1LD1LC_0RE1RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_0RD0RB_0LA1RE_1RD1RC_0LE1LD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
