(* BSIM7_5390.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5390) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51206000138839 ops=25217703 p=12 *)
Lemma bsim_5390_00 : halts (TM_from_str "1RB0RF_0RC0RA_1LD0RD_0LE---_1LA1LE_1RG0LD_0RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25217719). vm_cast_no_check (eq_refl (Some true)). Qed.
