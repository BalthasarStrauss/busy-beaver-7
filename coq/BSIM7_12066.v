(* BSIM7_12066.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12066) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89139852481634 ops=36705188 p=10 *)
Lemma bsim_12066_00 : halts (TM_from_str "1RB1LE_0RC1RA_1RD0RA_1LB0RG_1LF0LE_0LB0LE_1LF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36705204). vm_cast_no_check (eq_refl (Some true)). Qed.
