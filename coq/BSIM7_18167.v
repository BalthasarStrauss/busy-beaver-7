(* BSIM7_18167.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18167) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=173970940092 ops=21529650 p=12 *)
Lemma bsim_18167_00 : halts (TM_from_str "1RB0LC_1LC0RE_1RE0LD_1RA1LA_0LD0RF_0RA1RG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21529666). vm_cast_no_check (eq_refl (Some true)). Qed.
