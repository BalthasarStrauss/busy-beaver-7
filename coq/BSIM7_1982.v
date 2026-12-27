(* BSIM7_1982.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1982) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49550557759 ops=28675489 p=12 *)
Lemma bsim_1982_00 : halts (TM_from_str "1RB1LF_1LC1RA_---0LD_1LE1RG_0RA0LB_0LE1RG_0RD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28675505). vm_cast_no_check (eq_refl (Some true)). Qed.
