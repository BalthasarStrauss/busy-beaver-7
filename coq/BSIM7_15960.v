(* BSIM7_15960.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15960) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31112456140691 ops=20736999 p=12 *)
Lemma bsim_15960_00 : halts (TM_from_str "1RB---_1LC1LD_1RB1LA_1RG0LE_1RF0LF_1LE1LB_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20737015). vm_cast_no_check (eq_refl (Some true)). Qed.
