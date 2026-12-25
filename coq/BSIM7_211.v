(* BSIM7_211.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 211) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=228192854761 ops=88473178 p=12 *)
Lemma bsim_211_00 : halts (TM_from_str "1RB1RC_1LC0RA_1RB0LD_0LE0RF_1RD0LF_1LE0RG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 88473194). vm_cast_no_check (eq_refl (Some true)). Qed.
