(* CTL7D_6526.v — 1 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6526) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6526_00 : ~halts (TM_from_str "1RB1RG_1RC1LF_0LD0LE_0RA1LC_0LD0RC_1LC1RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RF_0RD0RE_0LA1RC_0RD0LC_1RC1LA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
