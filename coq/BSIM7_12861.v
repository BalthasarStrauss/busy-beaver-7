(* BSIM7_12861.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12861) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=206409197268 ops=31552534 p=8 *)
Lemma bsim_12861_00 : halts (TM_from_str "1RB0RE_1LC0LE_1RD0LB_0RG1RA_1LC1RF_1LF0RD_0RE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31552550). vm_cast_no_check (eq_refl (Some true)). Qed.
