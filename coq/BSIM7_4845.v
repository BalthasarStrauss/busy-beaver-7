(* BSIM7_4845.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4845) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59256329483420 ops=31747785 p=10 *)
Lemma bsim_4845_00 : halts (TM_from_str "1RB---_0RC1LC_1LD1RF_0LE0LD_1RA1LD_1RE0RG_0LG0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31747801). vm_cast_no_check (eq_refl (Some true)). Qed.
