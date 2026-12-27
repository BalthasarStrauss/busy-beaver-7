(* BSIM7_10875.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10875) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104537043974 ops=45757133 p=12 *)
Lemma bsim_10875_00 : halts (TM_from_str "1RB1RD_1LC0RD_1RD1LC_1RA0LE_1RF1LD_1RG1LA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45757149). vm_cast_no_check (eq_refl (Some true)). Qed.
