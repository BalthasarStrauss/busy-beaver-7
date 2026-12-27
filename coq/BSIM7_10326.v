(* BSIM7_10326.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10326) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9977882793002 ops=44031723 p=6 *)
Lemma bsim_10326_00 : halts (TM_from_str "1RB1LG_1LC1RE_1RC0LD_0LC0RE_1RF---_0RA1RG_0RF0LG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 44031739). vm_cast_no_check (eq_refl (Some true)). Qed.
