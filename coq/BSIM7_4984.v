(* BSIM7_4984.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4984) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19685084706403 ops=21751240 p=12 *)
Lemma bsim_4984_00 : halts (TM_from_str "1RB0RA_1LC1LF_1LA1LD_0LE---_1LB0LC_1LE1RG_1LE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21751256). vm_cast_no_check (eq_refl (Some true)). Qed.
