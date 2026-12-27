(* BSIM7_4571.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4571) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26656110492318 ops=27215463 p=12 *)
Lemma bsim_4571_00 : halts (TM_from_str "1RB0RD_1LC---_0LF1RA_1RE0LE_0RC0RF_1LG0RD_1LD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27215479). vm_cast_no_check (eq_refl (Some true)). Qed.
