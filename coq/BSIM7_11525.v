(* BSIM7_11525.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11525) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32990910247758 ops=25164812 p=12 *)
Lemma bsim_11525_00 : halts (TM_from_str "1RB1LD_1RC0RF_1LA---_0RE0LD_1LC1LC_1RG1LA_1RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25164828). vm_cast_no_check (eq_refl (Some true)). Qed.
