(* BSIM7_18328.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18328) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32037336204332 ops=22817447 p=12 *)
Lemma bsim_18328_00 : halts (TM_from_str "1RB0LE_1LC0RA_1RB1LD_1LE---_0RF0LG_0RA0LB_0LF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22817463). vm_cast_no_check (eq_refl (Some true)). Qed.
