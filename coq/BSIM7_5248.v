(* BSIM7_5248.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5248) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71712954825434 ops=27553267 p=8 *)
Lemma bsim_5248_00 : halts (TM_from_str "1RB1RG_1RC1RD_1RD1RG_1LE0LF_---0LD_1RA0LB_1LC0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27553283). vm_cast_no_check (eq_refl (Some true)). Qed.
