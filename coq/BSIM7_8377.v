(* BSIM7_8377.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8377) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=228768063257490 ops=39367485 p=12 *)
Lemma bsim_8377_00 : halts (TM_from_str "1RB1LF_1LC0RD_1LF1RD_0RB1RE_1RD0LD_1LA1LG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39367501). vm_cast_no_check (eq_refl (Some true)). Qed.
