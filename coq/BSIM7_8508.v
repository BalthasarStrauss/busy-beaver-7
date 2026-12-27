(* BSIM7_8508.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8508) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63331840400028 ops=40194540 p=12 *)
Lemma bsim_8508_00 : halts (TM_from_str "1RB---_1LC1LB_1RD0LB_0RF1RE_1RD0RC_1RG0LB_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40194556). vm_cast_no_check (eq_refl (Some true)). Qed.
