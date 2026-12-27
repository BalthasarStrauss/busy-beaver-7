(* BSIM7_5362.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5362) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51240346259 ops=21955135 p=12 *)
Lemma bsim_5362_00 : halts (TM_from_str "1RB0RD_1LC1RA_0LE1LD_1LE1LC_1LF1LA_1RG1LD_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21955151). vm_cast_no_check (eq_refl (Some true)). Qed.
