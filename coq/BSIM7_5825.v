(* BSIM7_5825.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5825) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=284262368621906 ops=33328632 p=12 *)
Lemma bsim_5825_00 : halts (TM_from_str "1RB1LA_0RC1RF_0LD---_1LE0RA_1LG1LA_1RE0RD_0RF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33328648). vm_cast_no_check (eq_refl (Some true)). Qed.
