(* BSIM7_10381.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10381) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=234492776876459 ops=44266476 p=9 *)
Lemma bsim_10381_00 : halts (TM_from_str "1RB0RE_1LC1LC_1RA0LD_0LC1LB_1RF1RE_1RG0RA_1LB---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 44266492). vm_cast_no_check (eq_refl (Some true)). Qed.
