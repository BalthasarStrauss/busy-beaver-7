(* BSIM7_7487.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7487) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=129607723625 ops=355725637 p=12 *)
Lemma bsim_7487_00 : halts (TM_from_str "1RB1RB_1RC1RG_1RD0RA_1LE0RC_0LF0LD_0LB0LF_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 355725653). vm_cast_no_check (eq_refl (Some true)). Qed.
