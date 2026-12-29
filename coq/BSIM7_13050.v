(* BSIM7_13050.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13050) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10112244172244 ops=32107932 p=12 *)
Lemma bsim_13050_00 : halts (TM_from_str "1RB---_1LC1RD_0LG0RD_0RB1RE_1LF0RG_1RA0LD_0RA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32107948). vm_cast_no_check (eq_refl (Some true)). Qed.
