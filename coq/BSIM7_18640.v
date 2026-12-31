(* BSIM7_18640.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18640) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23648601263296 ops=24134337 p=12 *)
Lemma bsim_18640_00 : halts (TM_from_str "1RB0LC_1RC0LD_1LA0LC_1LA1RE_0RF0RG_1RD1LG_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24134353). vm_cast_no_check (eq_refl (Some true)). Qed.
