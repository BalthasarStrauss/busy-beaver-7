(* BSIM7_3397.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3397) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1119927460255 ops=38924139 p=6 *)
Lemma bsim_3397_00 : halts (TM_from_str "1RB0RA_0LC0RB_1LE0RD_1LB---_1LF0LA_1RA1LG_1LB1LC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 38924155). vm_cast_no_check (eq_refl (Some true)). Qed.
