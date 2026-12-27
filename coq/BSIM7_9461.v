(* BSIM7_9461.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9461) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79705180300687 ops=42520021 p=12 *)
Lemma bsim_9461_00 : halts (TM_from_str "1RB---_0RC0LF_1RD1RE_1LE0LG_1RF0LD_1RA1RB_0LB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42520037). vm_cast_no_check (eq_refl (Some true)). Qed.
