(* BSIM7_15863.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15863) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23428993287036 ops=22376603 p=12 *)
Lemma bsim_15863_00 : halts (TM_from_str "1RB---_0RC0RF_0RD0LC_1RE0RA_1LF0LD_1RB0LG_0LE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22376619). vm_cast_no_check (eq_refl (Some true)). Qed.
