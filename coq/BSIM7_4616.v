(* BSIM7_4616.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4616) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35965307752 ops=33648933 p=9 *)
Lemma bsim_4616_00 : halts (TM_from_str "1RB0LG_0RC0LD_1LD1RE_1LB0LA_0RF---_1LD0RG_1RF1RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 33648949). vm_cast_no_check (eq_refl (Some true)). Qed.
