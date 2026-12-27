(* BSIM7_5848.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5848) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85534859823 ops=36204209 p=12 *)
Lemma bsim_5848_00 : halts (TM_from_str "1RB0LE_1LC1RA_1LA1LD_1LC1LD_1LF1LA_1RG0RB_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36204225). vm_cast_no_check (eq_refl (Some true)). Qed.
