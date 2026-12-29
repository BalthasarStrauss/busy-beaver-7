(* BSIM7_13650.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13650) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8220566245685 ops=21527793 p=12 *)
Lemma bsim_13650_00 : halts (TM_from_str "1RB0RB_0RC---_0RD0LA_1LE1LG_0LF1LC_0LG1LE_0RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21527809). vm_cast_no_check (eq_refl (Some true)). Qed.
