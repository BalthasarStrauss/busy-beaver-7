(* BSIM7_13490.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13490) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19457046224299 ops=22094026 p=12 *)
Lemma bsim_13490_00 : halts (TM_from_str "1RB0RD_1LC0RE_1LA0LD_0RE0LF_0RF1RB_1LG1RA_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22094042). vm_cast_no_check (eq_refl (Some true)). Qed.
