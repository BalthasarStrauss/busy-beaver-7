(* BSIM7_12201.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12201) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=99716668602 ops=37046564 p=12 *)
Lemma bsim_12201_00 : halts (TM_from_str "1RB0RF_1LC1RG_---1LD_0RE0LA_0LF1RA_1LD1LE_0RC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37046580). vm_cast_no_check (eq_refl (Some true)). Qed.
