(* BSIM7_4128.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4128) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=410125794573 ops=35000847 p=4 *)
Lemma bsim_4128_00 : halts (TM_from_str "1RB1RG_1RC0RE_1LD1RE_1LE0LD_1RF0LD_0RB0RA_0RF---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 35000863). vm_cast_no_check (eq_refl (Some true)). Qed.
