(* BSIM7_10047.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10047) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67176561905493 ops=20220964 p=12 *)
Lemma bsim_10047_00 : halts (TM_from_str "1RB0RG_1LC1RA_1LA0LD_1RE0LB_1LF---_0RB1RF_0LC1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20220980). vm_cast_no_check (eq_refl (Some true)). Qed.
