(* BSIM7_17740.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17740) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17983213241 ops=24315368 p=6 *)
Lemma bsim_17740_00 : halts (TM_from_str "1RB1LG_1RC0RC_0RD0RG_0RE1RG_1RF---_1LA0LG_0LF0RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 24315384). vm_cast_no_check (eq_refl (Some true)). Qed.
