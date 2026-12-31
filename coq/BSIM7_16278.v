(* BSIM7_16278.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16278) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35683555566193 ops=20742346 p=9 *)
Lemma bsim_16278_00 : halts (TM_from_str "1RB0RG_0RC1LG_1LD---_1LE0LG_1LG0LF_0LE0LD_1RA0RB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 20742362). vm_cast_no_check (eq_refl (Some true)). Qed.
