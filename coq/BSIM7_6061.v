(* BSIM7_6061.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6061) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=124045434612850 ops=37421836 p=7 *)
Lemma bsim_6061_00 : halts (TM_from_str "1RB0RA_1RC0RA_1LD1RG_1RC1LE_1RF0LD_1LA0LF_---0RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 37421852). vm_cast_no_check (eq_refl (Some true)). Qed.
