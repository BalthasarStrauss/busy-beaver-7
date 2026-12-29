(* BSIM7_13316.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13316) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51907574908166 ops=22318783 p=4 *)
Lemma bsim_13316_00 : halts (TM_from_str "1RB0LD_1RC0RE_1LD1RG_1RA1LA_1RF1LF_1RA0LE_1LF---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 22318799). vm_cast_no_check (eq_refl (Some true)). Qed.
