(* BSIM7_1079.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1079) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=857663995585 ops=21069512 p=12 *)
Lemma bsim_1079_00 : halts (TM_from_str "1RB---_1RC1RA_1RD1RD_1LE0RB_0RB0LF_0LG0LD_0RD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21069528). vm_cast_no_check (eq_refl (Some true)). Qed.
