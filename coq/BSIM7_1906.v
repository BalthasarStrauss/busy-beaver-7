(* BSIM7_1906.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1906) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102121449099 ops=27553087 p=9 *)
Lemma bsim_1906_00 : halts (TM_from_str "1RB0RE_1LC0RA_---1LD_1LE0LA_0LF0LG_1LA0RG_1RA0LB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 27553103). vm_cast_no_check (eq_refl (Some true)). Qed.
