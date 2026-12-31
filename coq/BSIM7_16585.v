(* BSIM7_16585.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16585) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109951362009887 ops=22324568 p=10 *)
Lemma bsim_16585_00 : halts (TM_from_str "1RB0LD_1RC0RE_1LA---_1RA0LE_1RF1LD_1RG1LE_0RD1RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22324584). vm_cast_no_check (eq_refl (Some true)). Qed.
