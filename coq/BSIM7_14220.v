(* BSIM7_14220.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14220) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66615653591287 ops=20221551 p=12 *)
Lemma bsim_14220_00 : halts (TM_from_str "1RB0RA_1LC1LD_1LE0LD_1LC1RA_0LF0LE_1RG1LA_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20221567). vm_cast_no_check (eq_refl (Some true)). Qed.
