(* BSIM7_3815.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3815) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46726830410 ops=24958442 p=12 *)
Lemma bsim_3815_00 : halts (TM_from_str "1RB1LE_1LC0RE_1LE1LD_1LC0LA_0LF1RG_1RA1LE_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24958458). vm_cast_no_check (eq_refl (Some true)). Qed.
