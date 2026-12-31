(* BSIM7_17902.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17902) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43176983629 ops=21075857 p=12 *)
Lemma bsim_17902_00 : halts (TM_from_str "1RB1LD_1LC0LD_---1RA_1RD0RE_1LF1RE_0LD1LG_0LE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21075873). vm_cast_no_check (eq_refl (Some true)). Qed.
