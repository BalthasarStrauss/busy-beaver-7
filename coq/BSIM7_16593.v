(* BSIM7_16593.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16593) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23428981900696 ops=22376603 p=12 *)
Lemma bsim_16593_00 : halts (TM_from_str "1RB---_0RC0RF_0RD1RE_1RE0RA_1LF0LD_1RB0LG_0LE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22376619). vm_cast_no_check (eq_refl (Some true)). Qed.
