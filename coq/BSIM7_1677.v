(* BSIM7_1677.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1677) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49178237801 ops=25059732 p=6 *)
Lemma bsim_1677_00 : halts (TM_from_str "1RB0LG_0LC0RB_1RE1LD_1LA0LF_1RB1LF_1LE0LE_---0RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 25059748). vm_cast_no_check (eq_refl (Some true)). Qed.
