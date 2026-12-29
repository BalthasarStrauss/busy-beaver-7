(* BSIM7_14674.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14674) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78743514634037 ops=21418883 p=7 *)
Lemma bsim_14674_00 : halts (TM_from_str "1RB0LC_1LA0RE_0LD---_0LB1LD_1RF1LG_1LA0RG_0RF0RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21418899). vm_cast_no_check (eq_refl (Some true)). Qed.
