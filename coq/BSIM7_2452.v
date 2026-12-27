(* BSIM7_2452.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2452) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47857283854817 ops=33871516 p=12 *)
Lemma bsim_2452_00 : halts (TM_from_str "1RB0RE_1LC0LD_1RA0RB_1LB0LG_1RD0RF_0RB---_0LE1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33871532). vm_cast_no_check (eq_refl (Some true)). Qed.
