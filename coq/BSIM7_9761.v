(* BSIM7_9761.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9761) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=177690125324393 ops=42816878 p=12 *)
Lemma bsim_9761_00 : halts (TM_from_str "1RB1LC_1LA0RE_1LD0LC_0LB0LF_1RB0RE_1RG0LG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42816894). vm_cast_no_check (eq_refl (Some true)). Qed.
