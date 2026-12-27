(* BSIM7_7012.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7012) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6198827810465 ops=31057276 p=6 *)
Lemma bsim_7012_00 : halts (TM_from_str "1RB0RE_0LC0RF_0RE1LD_1LC0LD_1RA0LF_1RC0LG_1LE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 31057292). vm_cast_no_check (eq_refl (Some true)). Qed.
