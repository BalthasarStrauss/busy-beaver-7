(* BSIM7_4824.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4824) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58773868471147 ops=29471569 p=12 *)
Lemma bsim_4824_00 : halts (TM_from_str "1RB0LG_1LC0RE_1RB0LD_1LC0LD_1LF1RG_0RA0RG_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471585). vm_cast_no_check (eq_refl (Some true)). Qed.
