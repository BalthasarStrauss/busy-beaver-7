(* BSIM7_4050.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4050) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68344402384 ops=41907594 p=12 *)
Lemma bsim_4050_00 : halts (TM_from_str "1RB1RE_1LC1LD_1RA0LD_1LB1RF_0RG1RA_1LG0RD_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41907610). vm_cast_no_check (eq_refl (Some true)). Qed.
