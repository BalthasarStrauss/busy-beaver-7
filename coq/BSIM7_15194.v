(* BSIM7_15194.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15194) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86338267821423 ops=26298859 p=12 *)
Lemma bsim_15194_00 : halts (TM_from_str "1RB0RG_1LC0RA_1RF0LD_1LE0LC_0LC0LE_0RA0RE_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26298875). vm_cast_no_check (eq_refl (Some true)). Qed.
