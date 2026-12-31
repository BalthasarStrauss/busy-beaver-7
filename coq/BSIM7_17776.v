(* BSIM7_17776.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17776) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12654554836917 ops=24884817 p=12 *)
Lemma bsim_17776_00 : halts (TM_from_str "1RB0LG_0LC0RB_1RE0LD_0LE1LD_1RA1LF_0LE0LA_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24884833). vm_cast_no_check (eq_refl (Some true)). Qed.
