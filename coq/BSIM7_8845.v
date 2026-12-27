(* BSIM7_8845.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8845) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105153498720624 ops=40774315 p=10 *)
Lemma bsim_8845_00 : halts (TM_from_str "1RB0LF_1LC1RE_1LD0LC_1LE0LC_0RF---_1LF1RG_0RA1RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 40774331). vm_cast_no_check (eq_refl (Some true)). Qed.
