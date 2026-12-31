(* BSIM7_17391.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17391) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64745838294 ops=21075677 p=12 *)
Lemma bsim_17391_00 : halts (TM_from_str "1RB1LC_1LA1LE_0LD0LE_1LA1RD_1LG0LF_1RF0RD_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21075693). vm_cast_no_check (eq_refl (Some true)). Qed.
