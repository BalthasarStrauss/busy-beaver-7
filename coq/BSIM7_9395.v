(* BSIM7_9395.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9395) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=305176960111994 ops=42199267 p=12 *)
Lemma bsim_9395_00 : halts (TM_from_str "1RB1LA_1LC0RB_1LG1LD_1LE---_0LF1LA_0RA0LC_1LE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42199283). vm_cast_no_check (eq_refl (Some true)). Qed.
