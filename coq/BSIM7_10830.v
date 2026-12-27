(* BSIM7_10830.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10830) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87658944064225 ops=45521846 p=12 *)
Lemma bsim_10830_00 : halts (TM_from_str "1RB1RG_0LC1LB_0LG1LD_0LE---_1LF0RA_1RA1LD_0RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45521862). vm_cast_no_check (eq_refl (Some true)). Qed.
