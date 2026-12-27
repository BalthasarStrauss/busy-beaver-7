(* BSIM7_9998.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9998) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135429274248532 ops=43740786 p=12 *)
Lemma bsim_9998_00 : halts (TM_from_str "1RB0RE_1LC1RG_1RE0LD_0RB1LF_0LD1RA_0LD0LF_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740802). vm_cast_no_check (eq_refl (Some true)). Qed.
