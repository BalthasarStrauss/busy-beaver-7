(* BSIM7_9989.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9989) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135429266736622 ops=43740786 p=12 *)
Lemma bsim_9989_00 : halts (TM_from_str "1RB0RC_1LA0RE_1RE1LD_0LC0LD_1RF---_0LG0RG_0LC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740802). vm_cast_no_check (eq_refl (Some true)). Qed.
