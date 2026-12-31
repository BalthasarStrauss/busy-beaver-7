(* BSIM7_17458.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17458) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45207125627238 ops=20769877 p=10 *)
Lemma bsim_17458_00 : halts (TM_from_str "1RB0LE_1RC0RE_1LD1RF_1LE0LD_1RC0RA_1RG---_0LE1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20769893). vm_cast_no_check (eq_refl (Some true)). Qed.
