(* BSIM7_3557.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3557) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25946491500206 ops=32548124 p=12 *)
Lemma bsim_3557_00 : halts (TM_from_str "1RB1LE_1RC0RG_0RD1RA_1LE0LF_0LA0LE_0RG---_1RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32548140). vm_cast_no_check (eq_refl (Some true)). Qed.
