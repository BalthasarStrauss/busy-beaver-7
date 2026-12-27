(* BSIM7_3615.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3615) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=923894847607423 ops=39668344 p=12 *)
Lemma bsim_3615_00 : halts (TM_from_str "1RB1RA_1LC0LD_1LD1LB_0LE0LB_1RF1LC_0RG---_1RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39668360). vm_cast_no_check (eq_refl (Some true)). Qed.
