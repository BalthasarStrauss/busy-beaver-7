(* BSIM7_9089.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9089) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102398899655322 ops=23023363 p=12 *)
Lemma bsim_9089_00 : halts (TM_from_str "1RB1LE_0RC---_1RD1RG_0RE0RB_1LF0LE_1RG0LA_0LF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23023379). vm_cast_no_check (eq_refl (Some true)). Qed.
