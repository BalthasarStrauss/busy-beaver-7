(* BSIM7_15707.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15707) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26656110492317 ops=27162071 p=12 *)
Lemma bsim_15707_00 : halts (TM_from_str "1RB0LD_1LC---_1RG0LD_1LE0RE_0LF0LC_0RC1LA_1RD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27162087). vm_cast_no_check (eq_refl (Some true)). Qed.
