(* BSIM7_10807.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10807) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=128512318103026 ops=45381147 p=12 *)
Lemma bsim_10807_00 : halts (TM_from_str "1RB0RC_1LC0RE_1RA0LD_1LC0LB_1RF---_0RC0RG_0RD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45381163). vm_cast_no_check (eq_refl (Some true)). Qed.
