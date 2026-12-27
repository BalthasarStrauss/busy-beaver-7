(* BSIM7_8145.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8145) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11623074881395 ops=36626511 p=10 *)
Lemma bsim_8145_00 : halts (TM_from_str "1RB1RD_1RC1RF_1LD0RG_0RF0LE_0LD0LB_0RA1RD_1LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36626527). vm_cast_no_check (eq_refl (Some true)). Qed.
