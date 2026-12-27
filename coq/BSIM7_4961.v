(* BSIM7_4961.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4961) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47686814015801 ops=31713924 p=12 *)
Lemma bsim_4961_00 : halts (TM_from_str "1RB0RE_1LC---_1RA0LD_1LC1LD_1RF1RG_1RG1RE_0RC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31713940). vm_cast_no_check (eq_refl (Some true)). Qed.
