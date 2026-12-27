(* BSIM7_9492.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9492) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76863969805264 ops=42574276 p=12 *)
Lemma bsim_9492_00 : halts (TM_from_str "1RB0LE_1LC0RG_1RC1LD_1LE0LC_1RF1RA_---0RG_1RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42574292). vm_cast_no_check (eq_refl (Some true)). Qed.
