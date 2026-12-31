(* BSIM7_17547.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17547) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88820884779385 ops=22248326 p=12 *)
Lemma bsim_17547_00 : halts (TM_from_str "1RB0LD_0RC0RA_1RD---_1RE0RG_1RF1LF_1RG0LF_1LE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22248342). vm_cast_no_check (eq_refl (Some true)). Qed.
