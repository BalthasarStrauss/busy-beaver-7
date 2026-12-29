(* BSIM7_2655.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2655) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13063401889 ops=18843118 p=12 *)
Lemma bsim_2655_00 : halts (TM_from_str "1RB1LD_1RC---_0LA0LE_0RB1LC_1RF1LE_1LF0RG_1RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 18843134). vm_cast_no_check (eq_refl (Some true)). Qed.
