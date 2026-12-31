(* BSIM7_18475.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18475) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5094967110016 ops=23426374 p=12 *)
Lemma bsim_18475_00 : halts (TM_from_str "1RB0LF_1RC0RA_1RD1RA_0RE1LF_1LF---_1LA0LG_1LF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23426390). vm_cast_no_check (eq_refl (Some true)). Qed.
