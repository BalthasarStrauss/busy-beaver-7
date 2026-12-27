(* BSIM7_5309.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5309) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58152603229065 ops=33935870 p=12 *)
Lemma bsim_5309_00 : halts (TM_from_str "1RB0RD_0RC1RE_1LD0RG_0LE---_1RA1LF_0LE0LF_0RC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33935886). vm_cast_no_check (eq_refl (Some true)). Qed.
