(* BSIM7_2463.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2463) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61380280067604 ops=33999133 p=12 *)
Lemma bsim_2463_00 : halts (TM_from_str "1RB0RD_1RC0LD_0LB---_0RF1RE_1LF1LG_1RA0LE_1LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33999149). vm_cast_no_check (eq_refl (Some true)). Qed.
