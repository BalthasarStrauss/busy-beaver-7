(* BSIM7_9848.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9848) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109778074868 ops=43119902 p=12 *)
Lemma bsim_9848_00 : halts (TM_from_str "1RB1LF_1LC1RD_1RF1LA_0RB0RE_0LA1RE_1LG0LD_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43119918). vm_cast_no_check (eq_refl (Some true)). Qed.
