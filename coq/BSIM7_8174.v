(* BSIM7_8174.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8174) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51500945392 ops=37933054 p=10 *)
Lemma bsim_8174_00 : halts (TM_from_str "1RB0RA_1LC1RC_1RE0LD_0LB0LC_1LA0RF_1RG---_1RB1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 37933070). vm_cast_no_check (eq_refl (Some true)). Qed.
