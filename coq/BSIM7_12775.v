(* BSIM7_12775.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12775) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11763258011869 ops=21389045 p=7 *)
Lemma bsim_12775_00 : halts (TM_from_str "1RB---_0RC0RF_1RD0RA_0RE0LD_1LF1RA_0LG0LF_1RA1LF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21389061). vm_cast_no_check (eq_refl (Some true)). Qed.
