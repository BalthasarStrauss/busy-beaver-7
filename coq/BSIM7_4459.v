(* BSIM7_4459.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4459) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=670206491155 ops=28932150 p=10 *)
Lemma bsim_4459_00 : halts (TM_from_str "1RB0RB_1LC0RC_1LD0LB_1RE0LC_0RF0RD_0RA0RG_0LE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 28932166). vm_cast_no_check (eq_refl (Some true)). Qed.
