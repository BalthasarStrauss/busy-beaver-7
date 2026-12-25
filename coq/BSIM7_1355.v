(* BSIM7_1355.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1355) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89846987061093 ops=22792366 p=12 *)
Lemma bsim_1355_00 : halts (TM_from_str "1RB0LE_1LC1RG_1LD0LC_1RA0RG_0RD0RF_0LG---_1RE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22792382). vm_cast_no_check (eq_refl (Some true)). Qed.
