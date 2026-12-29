(* BSIM7_2458.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2458) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28574677175 ops=16443247 p=4 *)
Lemma bsim_2458_00 : halts (TM_from_str "1RB---_1LC0RA_0LE0RD_1LE0RB_1LF0LG_1RG0LD_0RC0RF") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 16443263). vm_cast_no_check (eq_refl (Some true)). Qed.
