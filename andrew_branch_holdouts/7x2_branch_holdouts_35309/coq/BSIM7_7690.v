(* BSIM7_7690.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7690) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8769599511998541 ops=464766705 p=12 *)
Lemma bsim_7690_00 : halts (TM_from_str "1RB0RA_1LC0RA_1RA1LD_0LE0LF_1LC0RF_1LD0LG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 464766721). vm_cast_no_check (eq_refl (Some true)). Qed.
