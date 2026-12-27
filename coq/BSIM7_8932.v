(* BSIM7_8932.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8932) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15794829726587 ops=41098429 p=12 *)
Lemma bsim_8932_00 : halts (TM_from_str "1RB1RC_0LA1RG_1RD0LG_1LE0RA_1LC0LF_0RD0LD_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41098445). vm_cast_no_check (eq_refl (Some true)). Qed.
