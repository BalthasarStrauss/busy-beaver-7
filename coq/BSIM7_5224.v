(* BSIM7_5224.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5224) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23648591011245 ops=24134339 p=12 *)
Lemma bsim_5224_00 : halts (TM_from_str "1RB1LC_1LC0RF_0LG0LD_1LE---_1LF0RE_1RG0RF_1LA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24134355). vm_cast_no_check (eq_refl (Some true)). Qed.
