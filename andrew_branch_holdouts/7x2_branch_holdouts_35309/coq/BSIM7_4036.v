(* BSIM7_4036.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4036) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=831590874360 ops=41477708 p=12 *)
Lemma bsim_4036_00 : halts (TM_from_str "1RB1LG_0RC1LC_1RD1RE_1LB0LD_0RA0RF_1RA0RE_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41477724). vm_cast_no_check (eq_refl (Some true)). Qed.
