(* BSIM7_9943.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9943) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102302634602331 ops=43472278 p=12 *)
Lemma bsim_9943_00 : halts (TM_from_str "1RB---_0LC0RG_0LD0LC_1RE1RG_0RF0RA_1RG0LD_1LC1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43472294). vm_cast_no_check (eq_refl (Some true)). Qed.
