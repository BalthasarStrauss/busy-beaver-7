(* BSIM7_1324.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1324) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51097575812 ops=20219464 p=12 *)
Lemma bsim_1324_00 : halts (TM_from_str "1RB1LE_1LC0RA_---0LD_1LA1LC_1RF1LE_0LA1RG_1LD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20219480). vm_cast_no_check (eq_refl (Some true)). Qed.
