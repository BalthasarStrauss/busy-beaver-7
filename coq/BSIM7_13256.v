(* BSIM7_13256.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13256) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38307918299506 ops=39261101 p=9 *)
Lemma bsim_13256_00 : halts (TM_from_str "1RB1RD_1RC0LA_1LA---_1RG1LE_1LA1LF_1LB0LE_0RA1RA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 39261117). vm_cast_no_check (eq_refl (Some true)). Qed.
