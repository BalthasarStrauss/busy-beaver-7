(* BSIM7_6775.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6775) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=130499186021 ops=38194349 p=12 *)
Lemma bsim_6775_00 : halts (TM_from_str "1RB0LG_1LC0RE_---0LD_1LA1LG_0RF1RE_1LB1RG_1LD0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38194365). vm_cast_no_check (eq_refl (Some true)). Qed.
