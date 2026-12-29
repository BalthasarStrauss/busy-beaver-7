(* BSIM7_6715.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6715) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=744321104500 ops=185053792 p=12 *)
Lemma bsim_6715_00 : halts (TM_from_str "1RB1LG_1LC0RA_---1LD_1LE1LG_1RF0LB_0RA1RE_0LD1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 185053808). vm_cast_no_check (eq_refl (Some true)). Qed.
