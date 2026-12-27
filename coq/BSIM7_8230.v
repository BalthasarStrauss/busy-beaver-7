(* BSIM7_8230.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8230) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=163935618117468 ops=38526191 p=12 *)
Lemma bsim_8230_00 : halts (TM_from_str "1RB0RF_1RC1RB_1LD0RE_---1LC_1RF0LE_0LG0RA_1RC1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38526207). vm_cast_no_check (eq_refl (Some true)). Qed.
