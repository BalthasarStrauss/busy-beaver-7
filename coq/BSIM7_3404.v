(* BSIM7_3404.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3404) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211106341588084 ops=38971805 p=9 *)
Lemma bsim_3404_00 : halts (TM_from_str "1RB1RA_1LC0RF_1LE0LD_0LB1LG_1RF---_0RA1LD_1LF0LB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 38971821). vm_cast_no_check (eq_refl (Some true)). Qed.
