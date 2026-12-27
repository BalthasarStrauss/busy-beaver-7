(* BSIM7_2359.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2359) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27945000021445 ops=32806471 p=12 *)
Lemma bsim_2359_00 : halts (TM_from_str "1RB---_1RC0RE_1LD1RA_0LF1RE_1RF0RC_1RB1LG_0LF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32806487). vm_cast_no_check (eq_refl (Some true)). Qed.
