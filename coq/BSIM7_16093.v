(* BSIM7_16093.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16093) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84749403457 ops=20134900 p=8 *)
Lemma bsim_16093_00 : halts (TM_from_str "1RB0LE_0LC0RF_0RA1LD_1LE0LG_1LA1RE_1LB0RF_1LE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20134916). vm_cast_no_check (eq_refl (Some true)). Qed.
