(* BSIM7_10565.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10565) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31622673495431 ops=23646371 p=12 *)
Lemma bsim_10565_00 : halts (TM_from_str "1RB1LF_1RC1RG_1RD0LF_1RE0RA_1LF---_0RF0LA_1RA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23646387). vm_cast_no_check (eq_refl (Some true)). Qed.
