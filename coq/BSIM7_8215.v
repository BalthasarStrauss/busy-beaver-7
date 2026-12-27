(* BSIM7_8215.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8215) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23321532760 ops=38406679 p=6 *)
Lemma bsim_8215_00 : halts (TM_from_str "1RB0RE_0RC1LD_1LA0RE_1RG0LE_0LF0LB_1RD---_1RA0LE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 38406695). vm_cast_no_check (eq_refl (Some true)). Qed.
