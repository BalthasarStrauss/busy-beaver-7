(* BSIM7_15425.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15425) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=81827131618618 ops=25511739 p=12 *)
Lemma bsim_15425_00 : halts (TM_from_str "1RB0LC_0RC1RF_1RD0RE_1LE1RG_1RF0LD_0RA1RE_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25511755). vm_cast_no_check (eq_refl (Some true)). Qed.
