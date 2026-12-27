(* BSIM7_11342.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11342) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=192111411138247 ops=46942158 p=7 *)
Lemma bsim_11342_00 : halts (TM_from_str "1RB---_0LC0RG_1LE0LD_1LB0RB_0LF0LD_0RF1LA_0RD0LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 46942174). vm_cast_no_check (eq_refl (Some true)). Qed.
