(* BSIM7_3460.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3460) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=166553217856694 ops=39490211 p=12 *)
Lemma bsim_3460_00 : halts (TM_from_str "1RB1RE_1RC0LD_0RD0LG_0LE0RC_1LF---_1RA0LF_1RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39490227). vm_cast_no_check (eq_refl (Some true)). Qed.
