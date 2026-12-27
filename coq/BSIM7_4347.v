(* BSIM7_4347.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4347) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35561702301818 ops=30950368 p=12 *)
Lemma bsim_4347_00 : halts (TM_from_str "1RB1LD_1RC1RE_0LA0RG_0RC1RE_1RG1LF_0LB0LF_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30950384). vm_cast_no_check (eq_refl (Some true)). Qed.
