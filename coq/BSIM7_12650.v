(* BSIM7_12650.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12650) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84744374956110 ops=24748261 p=12 *)
Lemma bsim_12650_00 : halts (TM_from_str "1RB1RD_1RC0RE_1LA0LC_0LE1LC_1RF0RG_0RA1RE_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24748277). vm_cast_no_check (eq_refl (Some true)). Qed.
