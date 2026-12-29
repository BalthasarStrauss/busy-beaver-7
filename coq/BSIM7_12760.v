(* BSIM7_12760.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12760) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=218620614241 ops=39102196 p=8 *)
Lemma bsim_12760_00 : halts (TM_from_str "1RB1LF_1LC0RE_1LF1LD_1LA1RE_1RG0RC_0LD1LD_---0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39102212). vm_cast_no_check (eq_refl (Some true)). Qed.
