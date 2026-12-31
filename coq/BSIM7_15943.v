(* BSIM7_15943.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15943) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35637100581743 ops=27805214 p=12 *)
Lemma bsim_15943_00 : halts (TM_from_str "1RB1RD_0RC1RF_1LD0RE_1LE0LC_1RA1LD_1LG0RG_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27805230). vm_cast_no_check (eq_refl (Some true)). Qed.
