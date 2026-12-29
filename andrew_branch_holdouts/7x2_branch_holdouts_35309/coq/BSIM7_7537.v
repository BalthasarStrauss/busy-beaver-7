(* BSIM7_7537.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7537) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8055911357582205 ops=385773978 p=12 *)
Lemma bsim_7537_00 : halts (TM_from_str "1RB---_0LC1LD_1LF1RD_0RE0RG_1RC0LG_0RB0LF_1RD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 385773994). vm_cast_no_check (eq_refl (Some true)). Qed.
