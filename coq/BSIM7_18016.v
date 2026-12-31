(* BSIM7_18016.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18016) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70368886785637 ops=20466202 p=11 *)
Lemma bsim_18016_00 : halts (TM_from_str "1RB0RG_1RC0RD_1RD---_0LE0RF_0LB1LE_1LG0RF_1RA1RG") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 20466218). vm_cast_no_check (eq_refl (Some true)). Qed.
