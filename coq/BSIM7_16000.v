(* BSIM7_16000.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16000) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82463667439992 ops=24248479 p=12 *)
Lemma bsim_16000_00 : halts (TM_from_str "1RB0RD_1LC0LF_1LE0LD_1LB0RE_1RA0LB_0LG1LA_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24248495). vm_cast_no_check (eq_refl (Some true)). Qed.
