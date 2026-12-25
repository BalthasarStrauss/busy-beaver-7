(* RRBA7_1339.v — 1 machine-checked BB(7) RRBA proofs (shard 1339) *)
From BusyCoq Require Import RRBA7_Base.

(* RRBA RL2 mir=False *)
Lemma rrba_1339_00 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD0LC_1RB1LD_1RA0RF_1RG1RA_1RD---") c0.
Proof. apply (rrba72_loop1_correct _ (8%nat, 16%nat) 1%nat 0%nat 10000%N). vm_cast_no_check (eq_refl true). Qed.
