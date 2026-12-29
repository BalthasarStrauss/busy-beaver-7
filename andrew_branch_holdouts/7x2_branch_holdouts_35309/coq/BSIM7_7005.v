(* BSIM7_7005.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7005) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1190812802205 ops=233819867 p=6 *)
Lemma bsim_7005_00 : halts (TM_from_str "1RB0RG_0LC0RB_0RA1LD_0LE0LA_1LA0LF_1LE1LB_---1LF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 233819883). vm_cast_no_check (eq_refl (Some true)). Qed.
