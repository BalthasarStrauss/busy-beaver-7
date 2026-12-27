(* BSIM7_4414.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4414) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82720310322 ops=22379501 p=12 *)
Lemma bsim_4414_00 : halts (TM_from_str "1RB1RD_1LC1RA_1LG1RD_0RA1LE_1LF0RF_---0LC_0LD0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22379517). vm_cast_no_check (eq_refl (Some true)). Qed.
