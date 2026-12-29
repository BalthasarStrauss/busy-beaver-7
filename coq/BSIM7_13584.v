(* BSIM7_13584.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13584) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75241760368234 ops=20971566 p=12 *)
Lemma bsim_13584_00 : halts (TM_from_str "1RB1RG_1LC1RG_1LD0LC_1RE0LA_1RA1LF_---0LE_0RB1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20971582). vm_cast_no_check (eq_refl (Some true)). Qed.
