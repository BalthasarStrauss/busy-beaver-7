(* BSIM7_12733.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12733) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51093331900572 ops=34800084 p=12 *)
Lemma bsim_12733_00 : halts (TM_from_str "1RB0RA_0LC0RA_0RD1LD_1LE---_0LF0LG_1LG0RD_1RA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34800100). vm_cast_no_check (eq_refl (Some true)). Qed.
