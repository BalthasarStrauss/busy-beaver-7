(* BSIM7_4514.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4514) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37502194000130 ops=20570945 p=12 *)
Lemma bsim_4514_00 : halts (TM_from_str "1RB1RD_1RC---_0RD0RC_1LE0LG_1LF0LE_0RF1RA_1LB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20570961). vm_cast_no_check (eq_refl (Some true)). Qed.
