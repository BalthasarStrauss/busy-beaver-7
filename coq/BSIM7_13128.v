(* BSIM7_13128.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13128) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20405234369273 ops=22396330 p=12 *)
Lemma bsim_13128_00 : halts (TM_from_str "1RB0LC_1LC1RD_1LA0LC_1RE0RE_0RF0LF_1LD0RG_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22396346). vm_cast_no_check (eq_refl (Some true)). Qed.
