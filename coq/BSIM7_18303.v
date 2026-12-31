(* BSIM7_18303.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18303) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74260519527324 ops=22531384 p=9 *)
Lemma bsim_18303_00 : halts (TM_from_str "1RB0LA_0RC0RD_1LD1RD_1LE0RA_---0LF_1LG1RF_1LB1RA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22531400). vm_cast_no_check (eq_refl (Some true)). Qed.
