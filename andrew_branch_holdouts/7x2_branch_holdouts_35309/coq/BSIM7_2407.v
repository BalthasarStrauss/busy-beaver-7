(* BSIM7_2407.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2407) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2953467997302 ops=16121531 p=12 *)
Lemma bsim_2407_00 : halts (TM_from_str "1RB0LG_0RC1RF_1RD0RF_0RE0RF_1LF---_0RA1RB_1LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 16121547). vm_cast_no_check (eq_refl (Some true)). Qed.
