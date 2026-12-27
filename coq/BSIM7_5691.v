(* BSIM7_5691.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5691) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=94271642584 ops=36071196 p=6 *)
Lemma bsim_5691_00 : halts (TM_from_str "1RB---_0LC0LA_1RF1LD_1LE0LB_1LC0RG_0LE1RG_0RF0LE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 36071212). vm_cast_no_check (eq_refl (Some true)). Qed.
