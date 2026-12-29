(* BSIM7_4800.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4800) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=492149424697 ops=10021583 p=11 *)
Lemma bsim_4800_00 : halts (TM_from_str "1RB1LF_0RC1LF_0RD0RA_1LE1RG_1LA---_1RC0LF_0RE0RF") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 10021599). vm_cast_no_check (eq_refl (Some true)). Qed.
