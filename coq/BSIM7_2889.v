(* BSIM7_2889.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2889) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=81032774995259 ops=36099791 p=12 *)
Lemma bsim_2889_00 : halts (TM_from_str "1RB0RE_0RC1RA_1LD0RG_0LE0LD_1RF1LD_1RA0LF_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36099807). vm_cast_no_check (eq_refl (Some true)). Qed.
