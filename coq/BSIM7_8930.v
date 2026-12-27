(* BSIM7_8930.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8930) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=548795338727864 ops=41091194 p=12 *)
Lemma bsim_8930_00 : halts (TM_from_str "1RB0RG_1LC1RE_1RD0LD_1RA0LC_1RF---_1LF0LG_1RF1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41091210). vm_cast_no_check (eq_refl (Some true)). Qed.
