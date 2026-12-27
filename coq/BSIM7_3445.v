(* BSIM7_3445.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3445) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=113661469848864 ops=39236267 p=12 *)
Lemma bsim_3445_00 : halts (TM_from_str "1RB0RC_1LC0RA_1RE1LD_1RA---_1LF0LB_1LB0LG_1LF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39236283). vm_cast_no_check (eq_refl (Some true)). Qed.
