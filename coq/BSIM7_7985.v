(* BSIM7_7985.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7985) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49366137941866 ops=20667946 p=10 *)
Lemma bsim_7985_00 : halts (TM_from_str "1RB0RE_0RC0RD_1LD1LG_0LE---_1RG0LF_1LE1LA_1RA1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20667962). vm_cast_no_check (eq_refl (Some true)). Qed.
