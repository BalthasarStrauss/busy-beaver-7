(* BSIM7_17121.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17121) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19417870811 ops=23765294 p=4 *)
Lemma bsim_17121_00 : halts (TM_from_str "1RB0LB_1LC0RE_1LD0LD_1LA0LF_0RA1RA_0RG0LG_1LB---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 23765310). vm_cast_no_check (eq_refl (Some true)). Qed.
