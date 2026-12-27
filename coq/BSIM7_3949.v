(* BSIM7_3949.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3949) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33891202833135 ops=26050603 p=12 *)
Lemma bsim_3949_00 : halts (TM_from_str "1RB0LG_1LC0RC_---0RD_0LG1RE_1LF1RA_1LG1LD_1RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26050619). vm_cast_no_check (eq_refl (Some true)). Qed.
