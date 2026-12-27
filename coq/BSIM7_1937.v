(* BSIM7_1937.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1937) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57472293289089 ops=28020671 p=8 *)
Lemma bsim_1937_00 : halts (TM_from_str "1RB0LC_0RC1RG_1LD1RE_0LA0LD_1RF0LD_1RB---_0RA1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28020687). vm_cast_no_check (eq_refl (Some true)). Qed.
