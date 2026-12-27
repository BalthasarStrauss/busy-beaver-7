(* BSIM7_7406.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7406) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11658092721775 ops=21333358 p=12 *)
Lemma bsim_7406_00 : halts (TM_from_str "1RB1RF_1LC0RC_1RD1LA_1LE0LD_1RC1LC_---0RG_0RE1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21333374). vm_cast_no_check (eq_refl (Some true)). Qed.
