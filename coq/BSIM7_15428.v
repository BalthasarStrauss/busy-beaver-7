(* BSIM7_15428.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15428) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72143817973 ops=26142491 p=12 *)
Lemma bsim_15428_00 : halts (TM_from_str "1RB1RA_0LC1RE_---1LD_0LE0LC_1LF0LG_1RA1LE_1RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26142507). vm_cast_no_check (eq_refl (Some true)). Qed.
