(* BSIM7_8683.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8683) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78766861238879 ops=40360228 p=12 *)
Lemma bsim_8683_00 : halts (TM_from_str "1RB0RE_1RC0RB_0RD0RE_1LE1LG_1LA0LF_0RC1LD_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40360244). vm_cast_no_check (eq_refl (Some true)). Qed.
