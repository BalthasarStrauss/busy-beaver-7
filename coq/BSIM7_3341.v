(* BSIM7_3341.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3341) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1509433485492 ops=38260629 p=6 *)
Lemma bsim_3341_00 : halts (TM_from_str "1RB---_1LC0RF_0RC0LD_1LE1LA_1RF0LF_1LG0RA_1RE0LB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 38260645). vm_cast_no_check (eq_refl (Some true)). Qed.
