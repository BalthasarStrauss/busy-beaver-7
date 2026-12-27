(* BSIM7_7891.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7891) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27610516570 ops=33271418 p=12 *)
Lemma bsim_7891_00 : halts (TM_from_str "1RB0LF_1RC0RG_1RD0LC_0LE1LA_1RG1LD_0LD---_0RC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33271434). vm_cast_no_check (eq_refl (Some true)). Qed.
