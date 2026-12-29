(* BSIM7_12535.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12535) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73696778461745 ops=33605835 p=12 *)
Lemma bsim_12535_00 : halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_0RE0LE_0LB1LC_0RC0RG_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33605851). vm_cast_no_check (eq_refl (Some true)). Qed.
