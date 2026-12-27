(* BSIM7_9397.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9397) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=141947145035 ops=42225466 p=12 *)
Lemma bsim_9397_00 : halts (TM_from_str "1RB1RD_1LC0RE_1LA1LD_1RE0LF_1RF1RA_0LG1LC_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42225482). vm_cast_no_check (eq_refl (Some true)). Qed.
