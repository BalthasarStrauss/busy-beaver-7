(* BSIM7_1321.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1321) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98592846118881 ops=22728613 p=12 *)
Lemma bsim_1321_00 : halts (TM_from_str "1RB0LE_0LC0RB_0RA1RD_1LC1LD_1LF---_0LG0LA_1RG1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22728629). vm_cast_no_check (eq_refl (Some true)). Qed.
