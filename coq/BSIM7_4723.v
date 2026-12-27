(* BSIM7_4723.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4723) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102121661069921 ops=33593126 p=12 *)
Lemma bsim_4723_00 : halts (TM_from_str "1RB0RA_0LC0LG_1RD1LC_0RE1LE_0LB0LF_1RA1LD_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33593142). vm_cast_no_check (eq_refl (Some true)). Qed.
