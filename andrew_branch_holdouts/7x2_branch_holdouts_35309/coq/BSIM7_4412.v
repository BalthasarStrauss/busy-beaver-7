(* BSIM7_4412.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4412) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108724249518843 ops=51975275 p=12 *)
Lemma bsim_4412_00 : halts (TM_from_str "1RB0LB_1LC0RE_---0LD_1LA1LF_1RA0RG_0LF0LD_1LA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51975291). vm_cast_no_check (eq_refl (Some true)). Qed.
