(* BSIM7_4700.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4700) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=93618889381 ops=30842800 p=12 *)
Lemma bsim_4700_00 : halts (TM_from_str "1RB1LE_0RC0RG_1RD0RF_1LA0RA_0RF0LC_1RC0LD_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30842816). vm_cast_no_check (eq_refl (Some true)). Qed.
