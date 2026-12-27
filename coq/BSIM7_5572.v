(* BSIM7_5572.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5572) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72240918258 ops=26175960 p=12 *)
Lemma bsim_5572_00 : halts (TM_from_str "1RB0LB_1LC0LD_0RF1LA_1RF0RE_1RA0RG_1LA1RD_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26175976). vm_cast_no_check (eq_refl (Some true)). Qed.
