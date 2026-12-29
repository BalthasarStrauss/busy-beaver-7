(* BSIM7_1042.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1042) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=222473441382 ops=2146652 p=8 *)
Lemma bsim_1042_00 : halts (TM_from_str "1RB1RE_1LC1RA_0LD0RC_1RE0LF_0RB0RG_1LC1LD_1LC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 2146668). vm_cast_no_check (eq_refl (Some true)). Qed.
