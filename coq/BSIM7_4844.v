(* BSIM7_4844.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4844) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16879256946582 ops=31518907 p=12 *)
Lemma bsim_4844_00 : halts (TM_from_str "1RB1RD_1LC1LG_---1RA_1RE0LD_0RF0RC_1LF1LD_0RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31518923). vm_cast_no_check (eq_refl (Some true)). Qed.
