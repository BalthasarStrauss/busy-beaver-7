(* BSIM7_2100.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2100) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3277760043420 ops=29865552 p=8 *)
Lemma bsim_2100_00 : halts (TM_from_str "1RB0RD_1RC0RB_1LD0RE_0LE0LC_1RB0LF_1LG---_0LC0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29865568). vm_cast_no_check (eq_refl (Some true)). Qed.
