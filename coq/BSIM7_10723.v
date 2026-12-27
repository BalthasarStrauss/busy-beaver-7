(* BSIM7_10723.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10723) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50830879601322 ops=44905606 p=12 *)
Lemma bsim_10723_00 : halts (TM_from_str "1RB0RF_0RC1LE_0RD0RA_1LA1RG_---1LF_1RC0LD_1LE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44905622). vm_cast_no_check (eq_refl (Some true)). Qed.
