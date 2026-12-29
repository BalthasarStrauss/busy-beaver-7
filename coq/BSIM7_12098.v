(* BSIM7_12098.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12098) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75312667391 ops=22670056 p=9 *)
Lemma bsim_12098_00 : halts (TM_from_str "1RB1RE_1LC1RA_1LE0LD_1RA0LB_0RA0RF_1RG0RA_1RD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22670072). vm_cast_no_check (eq_refl (Some true)). Qed.
