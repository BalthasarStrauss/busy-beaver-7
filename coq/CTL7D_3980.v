(* CTL7D_3980.v — 2 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3980) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3980_00 : ~halts (TM_from_str "1RB1RG_1RC1RD_1RD1RC_1LE0RA_1RF0LF_1LC0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LD_1LD1LC_1RE0LA_1LF0RF_1RC0RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3980_01 : ~halts (TM_from_str "1RB1RG_1RC1RE_1LD0RC_1LE1LB_1RA0LF_1RB1LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LE_1RD0LC_1RE1RB_1LA0RF_1LB1RB_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
