(* BSIM7_7479.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7479) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39873159080816 ops=22997337 p=10 *)
Lemma bsim_7479_00 : halts (TM_from_str "1RB0LG_1LC0RD_1LA0LB_0RF1RE_0RB---_0RE1LE_0LA0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22997353). vm_cast_no_check (eq_refl (Some true)). Qed.
