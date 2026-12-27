(* BSIM7_9668.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9668) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49601192764330 ops=31152736 p=12 *)
Lemma bsim_9668_00 : halts (TM_from_str "1RB---_1LC0LG_1RE1LD_0LE0LA_1RF0RE_1LB0RE_1LB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31152752). vm_cast_no_check (eq_refl (Some true)). Qed.
