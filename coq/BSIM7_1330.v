(* BSIM7_1330.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1330) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58372784781 ops=20552569 p=12 *)
Lemma bsim_1330_00 : halts (TM_from_str "1RB1LE_1RC1LE_1LC1LD_1RF0RA_0LB1RD_---0RG_1RE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20552585). vm_cast_no_check (eq_refl (Some true)). Qed.
