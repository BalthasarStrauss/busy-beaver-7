(* BSIM7_2659.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2659) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13063401895 ops=18843118 p=12 *)
Lemma bsim_2659_00 : halts (TM_from_str "1RB1LD_1RC---_0LA0LE_1RC1LC_1RF1LE_1LF0RG_1RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 18843134). vm_cast_no_check (eq_refl (Some true)). Qed.
