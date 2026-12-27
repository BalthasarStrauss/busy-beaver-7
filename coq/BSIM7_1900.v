(* BSIM7_1900.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1900) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15123051839691 ops=27469978 p=12 *)
Lemma bsim_1900_00 : halts (TM_from_str "1RB---_1RC0RG_1LD1RA_0RC0RE_1LA1LF_0LE0LF_1RD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27469994). vm_cast_no_check (eq_refl (Some true)). Qed.
