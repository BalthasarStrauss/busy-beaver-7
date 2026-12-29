(* BSIM7_1685.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1685) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1498048991819 ops=4025344 p=12 *)
Lemma bsim_1685_00 : halts (TM_from_str "1RB1LD_1LC0RG_---1RA_1RE0LD_0RF0RE_0LB1RA_1LE1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 4025360). vm_cast_no_check (eq_refl (Some true)). Qed.
