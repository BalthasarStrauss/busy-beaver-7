(* BSIM7_14950.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14950) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35184556643318 ops=22282282 p=12 *)
Lemma bsim_14950_00 : halts (TM_from_str "1RB0LF_0RC0RB_1LC0RD_1RG1RE_1LA1LF_0LE1LD_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22282298). vm_cast_no_check (eq_refl (Some true)). Qed.
