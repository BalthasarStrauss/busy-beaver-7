(* BSIM7_3476.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3476) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45425332248 ops=21421243 p=12 *)
Lemma bsim_3476_00 : halts (TM_from_str "1RB1RC_0RC1RG_1LD0RF_1LE1LC_1RG1LF_0LD0LA_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21421259). vm_cast_no_check (eq_refl (Some true)). Qed.
