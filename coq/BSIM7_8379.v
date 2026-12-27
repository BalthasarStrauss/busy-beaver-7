(* BSIM7_8379.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8379) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55331880926515 ops=39383844 p=8 *)
Lemma bsim_8379_00 : halts (TM_from_str "1RB0LA_1RC1RE_0RD1RG_1LE0RF_1LA1RD_1RA1LA_---1LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39383860). vm_cast_no_check (eq_refl (Some true)). Qed.
