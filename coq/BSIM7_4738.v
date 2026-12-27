(* BSIM7_4738.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4738) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=157515570229780 ops=35021177 p=12 *)
Lemma bsim_4738_00 : halts (TM_from_str "1RB0RD_1LC1LD_1RF0LD_1RE1LE_0LF1RG_1RA1RC_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35021193). vm_cast_no_check (eq_refl (Some true)). Qed.
