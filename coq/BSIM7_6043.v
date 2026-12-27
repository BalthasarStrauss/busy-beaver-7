(* BSIM7_6043.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6043) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61600414481711 ops=37209541 p=12 *)
Lemma bsim_6043_00 : halts (TM_from_str "1RB1RA_1RC0RE_1LD1LC_0RA0LC_0RF1RD_1RG1RD_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37209557). vm_cast_no_check (eq_refl (Some true)). Qed.
