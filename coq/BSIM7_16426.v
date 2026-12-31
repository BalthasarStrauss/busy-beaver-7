(* BSIM7_16426.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16426) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31669892272495 ops=21815073 p=10 *)
Lemma bsim_16426_00 : halts (TM_from_str "1RB1RE_0RC1RF_1LD0RG_0LE0LD_1RA1LD_0RA0LC_1LE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21815089). vm_cast_no_check (eq_refl (Some true)). Qed.
