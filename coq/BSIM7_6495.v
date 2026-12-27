(* BSIM7_6495.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6495) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31165259550534 ops=21532037 p=12 *)
Lemma bsim_6495_00 : halts (TM_from_str "1RB0LD_1RC0RG_1LD0LC_1RE0LC_0RA1RF_1RF0RD_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21532053). vm_cast_no_check (eq_refl (Some true)). Qed.
