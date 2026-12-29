(* BSIM7_13231.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13231) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211106308034342 ops=35790915 p=12 *)
Lemma bsim_13231_00 : halts (TM_from_str "1RB0RG_1RC1RF_1LD1RA_0LE0LD_1LA1LE_0RC0LC_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35790931). vm_cast_no_check (eq_refl (Some true)). Qed.
