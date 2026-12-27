(* BSIM7_2332.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2332) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63756451121973 ops=32464160 p=12 *)
Lemma bsim_2332_00 : halts (TM_from_str "1RB0RE_1RC0RB_1LD1RA_1RB1LE_0LC1RF_1RG0LD_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32464176). vm_cast_no_check (eq_refl (Some true)). Qed.
