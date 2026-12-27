(* BSIM7_2754.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2754) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61951726471290 ops=30910364 p=12 *)
Lemma bsim_2754_00 : halts (TM_from_str "1RB1RA_0RC0RG_1LC1RD_1RE1LD_1RF0LE_0RA0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30910380). vm_cast_no_check (eq_refl (Some true)). Qed.
