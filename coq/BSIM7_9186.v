(* BSIM7_9186.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9186) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55382925995378 ops=35914551 p=8 *)
Lemma bsim_9186_00 : halts (TM_from_str "1RB0RD_1LC1RA_0LF0LD_0LE0LD_1LF---_1RF0RG_0RA0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 35914567). vm_cast_no_check (eq_refl (Some true)). Qed.
