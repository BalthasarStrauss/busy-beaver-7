(* BSIM7_13083.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13083) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50039984675365 ops=35728430 p=12 *)
Lemma bsim_13083_00 : halts (TM_from_str "1RB---_1RC1RB_1RD0LF_0RE1RG_0LF0RA_1LC1LF_1RD0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35728446). vm_cast_no_check (eq_refl (Some true)). Qed.
