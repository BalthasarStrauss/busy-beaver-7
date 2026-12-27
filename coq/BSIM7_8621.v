(* BSIM7_8621.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8621) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82512359492513 ops=33474308 p=7 *)
Lemma bsim_8621_00 : halts (TM_from_str "1RB0LC_0LC0LG_1RE1LD_1LB0RE_1RF0RE_0RD1RD_---0LA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 33474324). vm_cast_no_check (eq_refl (Some true)). Qed.
