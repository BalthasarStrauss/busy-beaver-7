(* BSIM7_15066.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15066) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24192766695 ops=25226325 p=12 *)
Lemma bsim_15066_00 : halts (TM_from_str "1RB1RA_0RC0RD_0RD---_1LE0RG_1LF0LD_0LB1LG_1LA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25226341). vm_cast_no_check (eq_refl (Some true)). Qed.
