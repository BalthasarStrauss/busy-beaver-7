(* BSIM7_1821.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1821) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61457798919237 ops=26557681 p=12 *)
Lemma bsim_1821_00 : halts (TM_from_str "1RB0RA_0LB1LC_0LD1LF_1LE---_0LF0LE_1RA0RG_1RD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26557697). vm_cast_no_check (eq_refl (Some true)). Qed.
