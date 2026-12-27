(* BSIM7_3010.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3010) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=290836491480 ops=31111417 p=12 *)
Lemma bsim_3010_00 : halts (TM_from_str "1RB0LE_0RC0RF_0RD1RA_1LE---_1LA0RD_1RG1RC_0RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31111433). vm_cast_no_check (eq_refl (Some true)). Qed.
