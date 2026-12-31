(* BSIM7_16610.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16610) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20519708533469 ops=22403846 p=12 *)
Lemma bsim_16610_00 : halts (TM_from_str "1RB1LF_1LC0RE_1LD0RD_1LA0LD_1RF0RG_1LD0RC_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22403862). vm_cast_no_check (eq_refl (Some true)). Qed.
