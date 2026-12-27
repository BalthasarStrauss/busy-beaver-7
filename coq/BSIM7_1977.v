(* BSIM7_1977.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1977) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46405715217281 ops=28612239 p=8 *)
Lemma bsim_1977_00 : halts (TM_from_str "1RB0RA_0LC0RF_1RA1LD_1LE1LG_1LB---_1RA1LC_0LF1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28612255). vm_cast_no_check (eq_refl (Some true)). Qed.
