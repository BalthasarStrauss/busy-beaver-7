(* BSIM7_9996.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9996) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101572000757876 ops=43740786 p=12 *)
Lemma bsim_9996_00 : halts (TM_from_str "1RB0RE_1LC0RG_1RE0LD_0RB1LF_0LD1RA_0LD0LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740802). vm_cast_no_check (eq_refl (Some true)). Qed.
