(* BSIM7_5630.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5630) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=147332799922269 ops=34170914 p=12 *)
Lemma bsim_5630_00 : halts (TM_from_str "1RB1RD_1RC0LF_1RD1RC_1LE0RA_1LC0LE_0LC0RG_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34170930). vm_cast_no_check (eq_refl (Some true)). Qed.
