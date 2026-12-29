(* BSIM7_15540.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15540) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1635241247626 ops=20089048 p=12 *)
Lemma bsim_15540_00 : halts (TM_from_str "1RB1RD_0RC---_0RD0LC_1RE0LG_1RF0RD_1LD0RA_0LF1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20089064). vm_cast_no_check (eq_refl (Some true)). Qed.
