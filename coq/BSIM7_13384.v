(* BSIM7_13384.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13384) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63744694661165 ops=30692560 p=12 *)
Lemma bsim_13384_00 : halts (TM_from_str "1RB1LC_1LC0RE_1RD0LC_0LA0RA_1LC1LF_1RG---_1RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30692576). vm_cast_no_check (eq_refl (Some true)). Qed.
