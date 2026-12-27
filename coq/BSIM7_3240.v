(* BSIM7_3240.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3240) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112942395052716 ops=28758545 p=9 *)
Lemma bsim_3240_00 : halts (TM_from_str "1RB1RF_1LC1RE_0LE1LD_0LE0LC_0RA1RB_1RG0LB_---0RB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 28758561). vm_cast_no_check (eq_refl (Some true)). Qed.
