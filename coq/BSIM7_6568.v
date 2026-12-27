(* BSIM7_6568.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6568) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30647095439 ops=31218183 p=12 *)
Lemma bsim_6568_00 : halts (TM_from_str "1RB0RC_0LC1RE_1RG1LD_0LE0LF_1RA1LA_1LC1LF_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31218199). vm_cast_no_check (eq_refl (Some true)). Qed.
