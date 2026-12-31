(* BSIM7_17435.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17435) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=30210620794 ops=24440543 p=4 *)
Lemma bsim_17435_00 : ~ halts (TM_from_str "1RB0RF_1LC0LG_0LE1LD_0LC0LE_1LF---_1RA1LG_0RG0LB") c0.
Proof. apply (accel_nonhalts _ 4 (N.to_nat 200000) 24440559). vm_cast_no_check (eq_refl (Some false)). Qed.
