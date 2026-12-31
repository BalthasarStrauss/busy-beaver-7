(* BSIM7_17937.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17937) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42607310158 ops=20964823 p=12 *)
Lemma bsim_17937_00 : halts (TM_from_str "1RB1LA_0RC0LD_1LC0LA_1LE1RE_1RF0RC_1RG0RD_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20964839). vm_cast_no_check (eq_refl (Some true)). Qed.
