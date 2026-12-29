(* BSIM7_13395.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13395) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83221429494 ops=31417829 p=12 *)
Lemma bsim_13395_00 : halts (TM_from_str "1RB1RC_1LC0LA_0RA0LD_1LE0LA_1RF1RG_0LB1RE_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31417845). vm_cast_no_check (eq_refl (Some true)). Qed.
