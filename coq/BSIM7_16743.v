(* BSIM7_16743.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16743) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43592354265 ops=22269357 p=12 *)
Lemma bsim_16743_00 : halts (TM_from_str "1RB1LC_0LC1RD_1LF1LA_1RB0LE_1RG1RC_---0LD_1RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22269373). vm_cast_no_check (eq_refl (Some true)). Qed.
