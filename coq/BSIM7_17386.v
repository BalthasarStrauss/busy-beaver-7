(* BSIM7_17386.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17386) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6797491429286 ops=20594062 p=12 *)
Lemma bsim_17386_00 : halts (TM_from_str "1RB0RA_1LC1RA_1RD1LC_1LF0LE_1LG1LD_1RA0LF_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20594078). vm_cast_no_check (eq_refl (Some true)). Qed.
