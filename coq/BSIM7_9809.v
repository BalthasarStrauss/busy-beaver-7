(* BSIM7_9809.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9809) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23915465655 ops=43000310 p=9 *)
Lemma bsim_9809_00 : halts (TM_from_str "1RB0RE_0RC0LE_1RD1RF_1LB1RA_1LD0LB_---0RG_0RA1LE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 43000326). vm_cast_no_check (eq_refl (Some true)). Qed.
