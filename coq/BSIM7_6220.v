(* BSIM7_6220.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6220) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=128669964261121 ops=37822741 p=12 *)
Lemma bsim_6220_00 : halts (TM_from_str "1RB0RD_1LC0LF_1LE0RA_1LC0RG_1RF0LD_---1RA_0RF1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37822757). vm_cast_no_check (eq_refl (Some true)). Qed.
