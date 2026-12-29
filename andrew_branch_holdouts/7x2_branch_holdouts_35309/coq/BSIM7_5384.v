(* BSIM7_5384.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5384) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148180944560 ops=87855179 p=10 *)
Lemma bsim_5384_00 : halts (TM_from_str "1RB1LA_0RC1RD_1RD0RF_1LA1LE_---0LF_1LG1RF_0LE0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 87855195). vm_cast_no_check (eq_refl (Some true)). Qed.
