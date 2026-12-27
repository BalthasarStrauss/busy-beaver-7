(* BSIM7_8523.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8523) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24294656592736 ops=20842858 p=10 *)
Lemma bsim_8523_00 : halts (TM_from_str "1RB1RF_0RC---_1RD0RE_1LE0LD_0LA1RA_1LG0RF_0RA1LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20842874). vm_cast_no_check (eq_refl (Some true)). Qed.
