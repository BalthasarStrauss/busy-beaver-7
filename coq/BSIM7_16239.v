(* BSIM7_16239.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16239) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69145119347569 ops=21049451 p=12 *)
Lemma bsim_16239_00 : halts (TM_from_str "1RB0RG_0LC0LG_1LB1LD_1LE0LC_0LF---_1RA0RG_1LC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21049467). vm_cast_no_check (eq_refl (Some true)). Qed.
