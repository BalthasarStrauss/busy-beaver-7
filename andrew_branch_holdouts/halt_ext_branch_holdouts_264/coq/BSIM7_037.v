(* BSIM7_037.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 37) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12050818099 ops=47092933 p=12 *)
Lemma bsim_037_00 : halts (TM_from_str "1RB1LC_0LC1RF_0LE1LD_1LE0RG_1LA0LA_0RD1RA_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47092949). vm_cast_no_check (eq_refl (Some true)). Qed.
