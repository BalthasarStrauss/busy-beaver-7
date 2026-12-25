(* BSIM7_1234.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1234) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67668718302 ops=21527021 p=12 *)
Lemma bsim_1234_00 : halts (TM_from_str "1RB0RE_0LC1RA_0LD1LD_0LE1LG_1LF1LB_0RB---_1LD0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21527037). vm_cast_no_check (eq_refl (Some true)). Qed.
