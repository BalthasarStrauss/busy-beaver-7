(* BSIM7_3537.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3537) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54221932496 ops=30936923 p=12 *)
Lemma bsim_3537_00 : halts (TM_from_str "1RB---_1RC1RB_1RD1RG_1LE0LF_0RA0LD_1LA1LG_1LF0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30936939). vm_cast_no_check (eq_refl (Some true)). Qed.
