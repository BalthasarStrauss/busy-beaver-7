(* BSIM7_17327.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17327) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14447912028812 ops=21256431 p=10 *)
Lemma bsim_17327_00 : halts (TM_from_str "1RB0RA_1LC0RB_1RC1LD_1LE0RE_0LF0RA_1LG1RG_0LC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21256447). vm_cast_no_check (eq_refl (Some true)). Qed.
