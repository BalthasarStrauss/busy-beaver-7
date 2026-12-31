(* BSIM7_16639.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16639) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42084711926863 ops=22557869 p=12 *)
Lemma bsim_16639_00 : halts (TM_from_str "1RB1RE_0RC---_1RD1LG_1LE1RD_0RF0RA_1LB1RD_1LC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22557885). vm_cast_no_check (eq_refl (Some true)). Qed.
