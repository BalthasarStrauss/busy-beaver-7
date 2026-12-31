(* BSIM7_15717.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15717) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=99780778263920 ops=27198631 p=10 *)
Lemma bsim_15717_00 : halts (TM_from_str "1RB0RE_1LC0LE_1LD0LC_1LA1LF_1RA1RE_1LG0LD_---1RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27198647). vm_cast_no_check (eq_refl (Some true)). Qed.
