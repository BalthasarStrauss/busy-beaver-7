(* BSIM7_13228.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13228) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119443363884336 ops=35596522 p=12 *)
Lemma bsim_13228_00 : halts (TM_from_str "1RB1LF_1RC0RB_1LD0RB_1LE0LC_1LA1RD_0LC1LG_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35596538). vm_cast_no_check (eq_refl (Some true)). Qed.
