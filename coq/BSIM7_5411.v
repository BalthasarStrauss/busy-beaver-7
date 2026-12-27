(* BSIM7_5411.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5411) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55801217971 ops=28299272 p=12 *)
Lemma bsim_5411_00 : halts (TM_from_str "1RB1LC_1RC0RE_1LA1LD_0RB1LG_1RD1LF_0LE1RB_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28299288). vm_cast_no_check (eq_refl (Some true)). Qed.
