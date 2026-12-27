(* BSIM7_7382.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7382) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56303391143 ops=20570708 p=10 *)
Lemma bsim_7382_00 : halts (TM_from_str "1RB1RE_1RC0RA_0LD1LG_1LF1RE_1RD0LC_---1LE_1LA0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20570724). vm_cast_no_check (eq_refl (Some true)). Qed.
