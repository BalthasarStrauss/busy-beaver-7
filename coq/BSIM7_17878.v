(* BSIM7_17878.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17878) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49178237801 ops=25059732 p=6 *)
Lemma bsim_17878_00 : halts (TM_from_str "1RB1LF_0LC0RB_1RE1LD_1LE0LF_1RB0LG_1LA0LA_---0RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 25059748). vm_cast_no_check (eq_refl (Some true)). Qed.
