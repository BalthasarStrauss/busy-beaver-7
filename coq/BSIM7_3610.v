(* BSIM7_3610.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3610) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7071274975076 ops=39531277 p=8 *)
Lemma bsim_3610_00 : halts (TM_from_str "1RB1LF_1RC1LC_0LD0RE_0LA1LD_1RC0RD_1LG0LB_---0LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39531293). vm_cast_no_check (eq_refl (Some true)). Qed.
