(* BSIM7_1318.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1318) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28155894915438 ops=22689087 p=12 *)
Lemma bsim_1318_00 : halts (TM_from_str "1RB0LG_0RC0RA_0RD1RF_1RE0RA_0LC---_1LA0LD_0LF1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22689103). vm_cast_no_check (eq_refl (Some true)). Qed.
