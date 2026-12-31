(* BSIM7_17942.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17942) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20777610334985 ops=21228360 p=12 *)
Lemma bsim_17942_00 : halts (TM_from_str "1RB0RA_1LC1RE_0RA0LD_1LE0LF_1RA0LG_---1LC_1RA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21228376). vm_cast_no_check (eq_refl (Some true)). Qed.
