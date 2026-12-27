(* BSIM7_3699.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3699) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58916818255 ops=25682056 p=12 *)
Lemma bsim_3699_00 : halts (TM_from_str "1RB1LE_1RC1RA_0LD0RF_1LA1LD_0LG1RF_---0RA_0RB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25682072). vm_cast_no_check (eq_refl (Some true)). Qed.
