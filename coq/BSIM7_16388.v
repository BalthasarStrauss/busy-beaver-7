(* BSIM7_16388.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16388) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41356286222003 ops=21599228 p=10 *)
Lemma bsim_16388_00 : halts (TM_from_str "1RB0LD_1RC0RF_1LA0LF_1LG1LE_1LA---_1LF0RA_0LA1LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21599244). vm_cast_no_check (eq_refl (Some true)). Qed.
