(* BSIM7_3584.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3584) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100080200505705 ops=36661142 p=12 *)
Lemma bsim_3584_00 : halts (TM_from_str "1RB1RF_1LC0RA_0RB1LD_0LE---_1LC0LG_0RB1RE_1RG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36661158). vm_cast_no_check (eq_refl (Some true)). Qed.
