(* BSIM7_5581.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5581) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55704531216 ops=27000097 p=12 *)
Lemma bsim_5581_00 : halts (TM_from_str "1RB0RC_0LC1RF_1RD1LC_---0RE_1RA1LF_0LG0LE_1RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27000113). vm_cast_no_check (eq_refl (Some true)). Qed.
