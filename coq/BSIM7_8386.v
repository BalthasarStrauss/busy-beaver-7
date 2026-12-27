(* BSIM7_8386.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8386) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4385311312869 ops=39399702 p=12 *)
Lemma bsim_8386_00 : halts (TM_from_str "1RB0RC_1LC0RE_1RA0LD_0LB1LG_1RF1RD_0RG---_0RC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39399718). vm_cast_no_check (eq_refl (Some true)). Qed.
