(* BSIM7_4264.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4264) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78220503054239 ops=20590487 p=12 *)
Lemma bsim_4264_00 : halts (TM_from_str "1RB1LC_1RC1RF_1LD0RE_1LB0LD_1RA1RB_0RB1RG_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20590503). vm_cast_no_check (eq_refl (Some true)). Qed.
