(* BSIM7_13648.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13648) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19708120043047 ops=21330126 p=12 *)
Lemma bsim_13648_00 : halts (TM_from_str "1RB0LD_1RC0RF_1LA0RE_0LA1LD_1RE0RA_1RG---_1RB0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21330142). vm_cast_no_check (eq_refl (Some true)). Qed.
