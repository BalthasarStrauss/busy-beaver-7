(* BSIM7_16244.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16244) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87373496087 ops=21063320 p=10 *)
Lemma bsim_16244_00 : halts (TM_from_str "1RB1LE_1LC1RF_---1RD_1RF0LA_1LA0LG_0RA0RE_0RD0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21063336). vm_cast_no_check (eq_refl (Some true)). Qed.
