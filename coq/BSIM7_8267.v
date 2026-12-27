(* BSIM7_8267.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8267) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=118518108095503 ops=38734113 p=10 *)
Lemma bsim_8267_00 : halts (TM_from_str "1RB0RC_0LA---_1LD0RF_1RE0LD_1LE1RF_1RE0RG_1LC1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 38734129). vm_cast_no_check (eq_refl (Some true)). Qed.
