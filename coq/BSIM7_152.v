(* BSIM7_152.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 152) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=836766732638982 ops=86460871 p=12 *)
Lemma bsim_152_00 : halts (TM_from_str "1RB1RA_1RC0RA_1RD1LD_1LC0LE_1LG1LF_1LA0LC_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 86460887). vm_cast_no_check (eq_refl (Some true)). Qed.
