(* BSIM7_5576.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5576) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34758327484579 ops=26280599 p=12 *)
Lemma bsim_5576_00 : halts (TM_from_str "1RB0RE_1RC1LG_1RD0LC_1RE1RG_1LF0RD_---1LC_1RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26280615). vm_cast_no_check (eq_refl (Some true)). Qed.
