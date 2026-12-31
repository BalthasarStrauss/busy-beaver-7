(* BSIM7_16686.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16686) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86387340397548 ops=22244523 p=9 *)
Lemma bsim_16686_00 : halts (TM_from_str "1RB0RA_0RC---_0RD0RE_1LE0RD_0LF1LG_0LG0LC_1RA1LE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22244539). vm_cast_no_check (eq_refl (Some true)). Qed.
