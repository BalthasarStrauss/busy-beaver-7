(* BSIM7_4977.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4977) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43176980617 ops=21075857 p=12 *)
Lemma bsim_4977_00 : halts (TM_from_str "1RB1RD_1LC0LG_---0RA_1LE1RD_0LG1LF_0LD0LB_1RG0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21075873). vm_cast_no_check (eq_refl (Some true)). Qed.
