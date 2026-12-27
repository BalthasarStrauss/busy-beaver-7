(* BSIM7_4362.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4362) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=474975713780187 ops=34172948 p=10 *)
Lemma bsim_4362_00 : halts (TM_from_str "1RB1RD_1RC0RE_1LD0LC_1LE0RD_1RF0LA_---1RG_0RC0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34172964). vm_cast_no_check (eq_refl (Some true)). Qed.
