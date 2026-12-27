(* BSIM7_5779.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5779) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41915012827453 ops=26645160 p=12 *)
Lemma bsim_5779_00 : halts (TM_from_str "1RB1LF_1LC0RD_1LA1LA_0RB0LE_1RD---_0LG1LC_0LD1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26645176). vm_cast_no_check (eq_refl (Some true)). Qed.
