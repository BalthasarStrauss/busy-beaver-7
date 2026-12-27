(* BSIM7_10651.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10651) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62207685871843 ops=35085247 p=12 *)
Lemma bsim_10651_00 : halts (TM_from_str "1RB0LE_1LC0RD_1LA0LD_0RB1RD_1LG1LF_1LG---_0RE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35085263). vm_cast_no_check (eq_refl (Some true)). Qed.
