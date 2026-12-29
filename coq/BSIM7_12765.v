(* BSIM7_12765.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12765) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91782956407803 ops=39899351 p=12 *)
Lemma bsim_12765_00 : halts (TM_from_str "1RB0RA_0RC0RA_1RD---_1LE1RD_1LF0LD_1RG0LE_0RB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39899367). vm_cast_no_check (eq_refl (Some true)). Qed.
