(* BSIM7_1909.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1909) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=656865229929 ops=7601946 p=12 *)
Lemma bsim_1909_00 : halts (TM_from_str "1RB0LG_0RC1RF_1RD0RF_0RE1RG_1LF---_0RA1RB_1LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7601962). vm_cast_no_check (eq_refl (Some true)). Qed.
