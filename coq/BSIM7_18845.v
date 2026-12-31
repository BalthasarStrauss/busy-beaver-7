(* BSIM7_18845.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18845) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37814107255987 ops=25139368 p=12 *)
Lemma bsim_18845_00 : halts (TM_from_str "1RB1RG_1RC0RA_1RD0LC_1LE1RF_1LA1LC_---0RE_0RE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25139384). vm_cast_no_check (eq_refl (Some true)). Qed.
