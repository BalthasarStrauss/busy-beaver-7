(* BSIM7_17875.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17875) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49178237801 ops=25059732 p=6 *)
Lemma bsim_17875_00 : halts (TM_from_str "1RB0LG_0LC0RB_1RA1LD_1LA0LE_1LF0LF_1RB1LE_---0RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 25059748). vm_cast_no_check (eq_refl (Some true)). Qed.
