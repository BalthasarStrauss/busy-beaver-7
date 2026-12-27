(* BSIM7_10897.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10897) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16090364753476 ops=45922243 p=12 *)
Lemma bsim_10897_00 : halts (TM_from_str "1RB0LC_1LA1RE_1LD0LF_1LA0RB_1LC0RD_0RG1LC_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45922259). vm_cast_no_check (eq_refl (Some true)). Qed.
