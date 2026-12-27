(* BSIM7_5876.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5876) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=321430870013038 ops=36759651 p=12 *)
Lemma bsim_5876_00 : halts (TM_from_str "1RB0LF_1LC0RB_1RF0LD_1LE1LA_1LA---_0RD0LG_0LC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36759667). vm_cast_no_check (eq_refl (Some true)). Qed.
