(* BSIM7_1856.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1856) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2435949229056 ops=6477284 p=12 *)
Lemma bsim_1856_00 : halts (TM_from_str "1RB0RC_1LA1RB_0RF1RD_1LE1RA_0LC0LE_0RB1RG_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 6477300). vm_cast_no_check (eq_refl (Some true)). Qed.
