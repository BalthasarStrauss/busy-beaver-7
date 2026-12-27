(* BSIM7_4395.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4395) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20519708533465 ops=21096204 p=12 *)
Lemma bsim_4395_00 : halts (TM_from_str "1RB0RA_1LC1RE_1RG0LD_1LE0LF_1RA0LG_---1LC_1RA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21096220). vm_cast_no_check (eq_refl (Some true)). Qed.
