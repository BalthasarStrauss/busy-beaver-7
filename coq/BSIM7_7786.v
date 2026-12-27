(* BSIM7_7786.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7786) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76493733984930 ops=30529696 p=12 *)
Lemma bsim_7786_00 : halts (TM_from_str "1RB0LA_0RC1RG_1RD0LD_1LE1RB_0RB0LF_0LE0LA_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30529712). vm_cast_no_check (eq_refl (Some true)). Qed.
