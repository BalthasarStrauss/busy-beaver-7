(* BSIM7_4222.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4222) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10828484795737 ops=28496260 p=12 *)
Lemma bsim_4222_00 : halts (TM_from_str "1RB0LE_1LC0RA_1LG1LD_1RA0RD_1LA0LF_1LC0LA_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28496276). vm_cast_no_check (eq_refl (Some true)). Qed.
