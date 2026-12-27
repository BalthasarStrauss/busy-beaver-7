(* BSIM7_5694.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5694) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43504858355095 ops=36125960 p=10 *)
Lemma bsim_5694_00 : halts (TM_from_str "1RB0RG_0RC0RA_1RD0LB_1LE0RG_0LF0LD_1RA1RB_0RF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36125976). vm_cast_no_check (eq_refl (Some true)). Qed.
