(* BSIM7_11561.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11561) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45221127925079 ops=30449899 p=12 *)
Lemma bsim_11561_00 : halts (TM_from_str "1RB1RB_1LC0RE_1LF1LD_1LE0LC_1RA1RF_0RE0RG_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30449915). vm_cast_no_check (eq_refl (Some true)). Qed.
