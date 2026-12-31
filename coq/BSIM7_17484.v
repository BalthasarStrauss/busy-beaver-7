(* BSIM7_17484.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17484) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48771792733 ops=23227628 p=12 *)
Lemma bsim_17484_00 : halts (TM_from_str "1RB0LB_1LC0RE_1RA0LD_1LE1RF_0LC0RG_0RD1LA_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227644). vm_cast_no_check (eq_refl (Some true)). Qed.
