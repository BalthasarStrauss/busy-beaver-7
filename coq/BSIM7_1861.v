(* BSIM7_1861.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1861) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9735468105044 ops=27083432 p=12 *)
Lemma bsim_1861_00 : halts (TM_from_str "1RB0LD_0RC0LE_1RD0RE_1LA0RF_1RA1RF_0LG---_0LD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27083448). vm_cast_no_check (eq_refl (Some true)). Qed.
