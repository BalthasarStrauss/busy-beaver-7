(* BSIM7_6068.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6068) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=305177212057863 ops=37449581 p=12 *)
Lemma bsim_6068_00 : halts (TM_from_str "1RB1RG_1RC1RB_0RD1RE_0LE0RA_1LF1RE_1RA0LF_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37449597). vm_cast_no_check (eq_refl (Some true)). Qed.
