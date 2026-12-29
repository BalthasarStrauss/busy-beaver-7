(* BSIM7_1908.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1908) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=656865229885 ops=7601946 p=12 *)
Lemma bsim_1908_00 : halts (TM_from_str "1RB0LF_0RC1RG_1RD0RG_0RE1RF_0LF---_1LA1LF_0RA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7601962). vm_cast_no_check (eq_refl (Some true)). Qed.
