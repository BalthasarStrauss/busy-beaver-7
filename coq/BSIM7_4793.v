(* BSIM7_4793.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4793) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88139567939006 ops=25490037 p=12 *)
Lemma bsim_4793_00 : halts (TM_from_str "1RB0RB_0LC0RE_1RD1LC_1RA1LE_1RF0LC_0RG0LD_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25490053). vm_cast_no_check (eq_refl (Some true)). Qed.
