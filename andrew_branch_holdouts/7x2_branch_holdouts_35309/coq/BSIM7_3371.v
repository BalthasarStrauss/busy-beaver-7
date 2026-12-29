(* BSIM7_3371.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3371) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11747763607941 ops=30052917 p=12 *)
Lemma bsim_3371_00 : halts (TM_from_str "1RB0RE_0RC0RF_1RD0RG_1LE0LD_1RA0LD_0RD---_0RE0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30052933). vm_cast_no_check (eq_refl (Some true)). Qed.
