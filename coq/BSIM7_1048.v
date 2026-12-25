(* BSIM7_1048.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1048) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=295999331904 ops=86371171 p=12 *)
Lemma bsim_1048_00 : halts (TM_from_str "1RB1RC_1RC0RG_1LD1LE_0LE1LD_1RF0LA_0RB0RC_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 86371187). vm_cast_no_check (eq_refl (Some true)). Qed.
