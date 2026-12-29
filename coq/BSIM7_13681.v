(* BSIM7_13681.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13681) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7493379747222 ops=20051636 p=12 *)
Lemma bsim_13681_00 : halts (TM_from_str "1RB---_0RC0RE_1RD1LA_1LE1LD_1RF0LD_0RG0RB_1RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20051652). vm_cast_no_check (eq_refl (Some true)). Qed.
