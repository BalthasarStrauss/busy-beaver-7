(* BSIM7_10662.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10662) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737505133923 ops=37082968 p=12 *)
Lemma bsim_10662_00 : halts (TM_from_str "1RB0LD_0LC---_0LD1LD_1RE1LC_0RG1RF_1RC0RE_1RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37082984). vm_cast_no_check (eq_refl (Some true)). Qed.
