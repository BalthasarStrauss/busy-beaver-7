(* BSIM7_10290.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10290) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104219431473675 ops=43916381 p=12 *)
Lemma bsim_10290_00 : halts (TM_from_str "1RB---_1LC0RB_0LD0LC_1RE1LC_0RF1RE_1LC0RG_1LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43916397). vm_cast_no_check (eq_refl (Some true)). Qed.
