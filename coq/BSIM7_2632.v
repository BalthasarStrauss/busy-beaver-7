(* BSIM7_2632.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2632) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10178893626386 ops=33315116 p=12 *)
Lemma bsim_2632_00 : halts (TM_from_str "1RB1LD_1RC0LE_0LA1RD_0RC0LB_0LF1LG_---1LB_0RG0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33315132). vm_cast_no_check (eq_refl (Some true)). Qed.
