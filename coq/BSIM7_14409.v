(* BSIM7_14409.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14409) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45207053003865 ops=20769865 p=10 *)
Lemma bsim_14409_00 : halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RB0RG_1RF---_0LD1RG_1RA0LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20769881). vm_cast_no_check (eq_refl (Some true)). Qed.
