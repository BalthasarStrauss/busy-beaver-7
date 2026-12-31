(* BSIM7_17177.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17177) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39000764403567 ops=23926446 p=12 *)
Lemma bsim_17177_00 : halts (TM_from_str "1RB0LA_1LC0RE_1LA0LD_1RA0LA_0RF0RG_0LD0LC_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23926462). vm_cast_no_check (eq_refl (Some true)). Qed.
