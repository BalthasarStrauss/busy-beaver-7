(* BSIM7_14321.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14321) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43176983629 ops=21075857 p=12 *)
Lemma bsim_14321_00 : halts (TM_from_str "1RB1RD_1LC0LG_---0RA_0LE0LB_1LF1RE_0LG1LD_1RG0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21075873). vm_cast_no_check (eq_refl (Some true)). Qed.
