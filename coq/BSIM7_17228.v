(* BSIM7_17228.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17228) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23786699452 ops=21544194 p=12 *)
Lemma bsim_17228_00 : halts (TM_from_str "1RB1LF_1LC1RD_1LE1RD_0RC0RE_1LA0LC_0LE1LG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21544210). vm_cast_no_check (eq_refl (Some true)). Qed.
