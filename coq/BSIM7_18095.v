(* BSIM7_18095.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18095) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=857668931393 ops=21069512 p=12 *)
Lemma bsim_18095_00 : halts (TM_from_str "1RB---_1RC1RA_1RD1RD_1LE0RB_0RB0LF_1LG0LD_0RB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21069528). vm_cast_no_check (eq_refl (Some true)). Qed.
