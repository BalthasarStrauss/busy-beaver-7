(* BSIM7_8844.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8844) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105153485482205 ops=40774305 p=10 *)
Lemma bsim_8844_00 : halts (TM_from_str "1RB1LG_1RC0RB_1LD0RB_1LA0RE_1RE1LF_0LD1LF_0LE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 40774321). vm_cast_no_check (eq_refl (Some true)). Qed.
