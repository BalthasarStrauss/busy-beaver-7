(* BSIM7_10751.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10751) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117411519232428 ops=45077177 p=6 *)
Lemma bsim_10751_00 : halts (TM_from_str "1RB---_0RC1RC_0LD1RG_1LE1LF_1RA0LE_1RC0RF_1RD1RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 45077193). vm_cast_no_check (eq_refl (Some true)). Qed.
