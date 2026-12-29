(* BSIM7_1874.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1874) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2435949229056 ops=6795858 p=12 *)
Lemma bsim_1874_00 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1LA_0LE1LG_1RF1LE_1LE0LC_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 6795874). vm_cast_no_check (eq_refl (Some true)). Qed.
