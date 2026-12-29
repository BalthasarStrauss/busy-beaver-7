(* BSIM7_14516.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14516) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46208434025 ops=22918677 p=12 *)
Lemma bsim_14516_00 : halts (TM_from_str "1RB1RG_0LC0RA_1RA1LD_1RE0RF_1LF1RD_0LC1LF_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22918693). vm_cast_no_check (eq_refl (Some true)). Qed.
