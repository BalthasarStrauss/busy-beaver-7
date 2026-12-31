(* BSIM7_17699.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17699) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24235348304715 ops=20649682 p=12 *)
Lemma bsim_17699_00 : halts (TM_from_str "1RB0RE_1RC0LD_1LD0RA_1LB1LC_1RF1RE_0LB0RG_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20649698). vm_cast_no_check (eq_refl (Some true)). Qed.
