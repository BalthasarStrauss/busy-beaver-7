(* BSIM7_7522.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7522) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30567354040151 ops=23566389 p=12 *)
Lemma bsim_7522_00 : halts (TM_from_str "1RB0LE_1RC0RF_1LD1RE_1LB0LD_1RF---_1RG0LC_0RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23566405). vm_cast_no_check (eq_refl (Some true)). Qed.
