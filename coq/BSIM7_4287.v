(* BSIM7_4287.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4287) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55853762980243 ops=23144388 p=12 *)
Lemma bsim_4287_00 : halts (TM_from_str "1RB0LA_1RC0RG_1RD0LD_1LE0RF_1LC0LE_1RA0RC_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23144404). vm_cast_no_check (eq_refl (Some true)). Qed.
