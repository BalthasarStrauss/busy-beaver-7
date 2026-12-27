(* BSIM7_7474.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7474) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19478193394271 ops=22872272 p=12 *)
Lemma bsim_7474_00 : halts (TM_from_str "1RB0RF_0RC1RA_1LD1RA_0LE0LD_1LB1LD_0RG---_0RD0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22872288). vm_cast_no_check (eq_refl (Some true)). Qed.
