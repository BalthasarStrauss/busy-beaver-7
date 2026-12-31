(* BSIM7_18574.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18574) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140709623087 ops=23614705 p=9 *)
Lemma bsim_18574_00 : halts (TM_from_str "1RB1LA_1LC0RG_0RA1LD_0LE---_0LF1LA_0LB0RG_0LC0RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23614721). vm_cast_no_check (eq_refl (Some true)). Qed.
