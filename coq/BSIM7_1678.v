(* BSIM7_1678.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1678) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26950591567554 ops=25091182 p=12 *)
Lemma bsim_1678_00 : halts (TM_from_str "1RB1RA_1LC0RG_1LE0LD_0LB0RA_0LF---_1LG0LA_0RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25091198). vm_cast_no_check (eq_refl (Some true)). Qed.
