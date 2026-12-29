(* BSIM7_12325.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12325) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103286715117 ops=28496806 p=12 *)
Lemma bsim_12325_00 : halts (TM_from_str "1RB0LG_0RC1LG_1RD0RE_1LE1RA_1RF0LD_0RB1LD_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28496822). vm_cast_no_check (eq_refl (Some true)). Qed.
