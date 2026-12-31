(* BSIM7_17712.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17712) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=93534528620483 ops=21269514 p=10 *)
Lemma bsim_17712_00 : halts (TM_from_str "1RB---_0RC0RD_0RD1RG_1LE0RE_0LF0LG_1RD0LE_0RA1LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21269530). vm_cast_no_check (eq_refl (Some true)). Qed.
