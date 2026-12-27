(* BSIM7_9643.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9643) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=163312951521578 ops=27231997 p=12 *)
Lemma bsim_9643_00 : halts (TM_from_str "1RB0LE_1RC1RA_1RD0RE_1LA0RB_0RF1LE_0RG0LB_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27232013). vm_cast_no_check (eq_refl (Some true)). Qed.
