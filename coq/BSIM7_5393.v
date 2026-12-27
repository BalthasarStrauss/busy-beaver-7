(* BSIM7_5393.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5393) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=113851123479887 ops=26077408 p=12 *)
Lemma bsim_5393_00 : halts (TM_from_str "1RB1LC_1LA0RF_1LD0LA_0RE0RG_1RA0LE_1RG1LF_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26077424). vm_cast_no_check (eq_refl (Some true)). Qed.
