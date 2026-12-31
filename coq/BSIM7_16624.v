(* BSIM7_16624.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16624) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78911717034602 ops=22510309 p=10 *)
Lemma bsim_16624_00 : halts (TM_from_str "1RB---_0LC0RB_0RE1LD_1LC0LF_1RB1RD_0LG1LA_0LB1LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22510325). vm_cast_no_check (eq_refl (Some true)). Qed.
