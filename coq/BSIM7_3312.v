(* BSIM7_3312.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3312) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=339573617018440 ops=35530346 p=12 *)
Lemma bsim_3312_00 : halts (TM_from_str "1RB1RC_0RC---_1RD0LE_1RE1RG_1LF0RG_1RA0LF_0LA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35530362). vm_cast_no_check (eq_refl (Some true)). Qed.
