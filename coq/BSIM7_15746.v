(* BSIM7_15746.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15746) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55627839177144 ops=27326508 p=8 *)
Lemma bsim_15746_00 : halts (TM_from_str "1RB1LD_1RC0LB_0RD1RF_1RE1LE_1LB0RA_---1RG_1RA1RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27326524). vm_cast_no_check (eq_refl (Some true)). Qed.
