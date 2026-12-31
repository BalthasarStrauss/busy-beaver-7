(* BSIM7_18219.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18219) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26831537108261 ops=22201067 p=12 *)
Lemma bsim_18219_00 : halts (TM_from_str "1RB1RA_1LC0RE_1LF0LD_1LA0LC_0RC1RG_1RA1LC_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22201083). vm_cast_no_check (eq_refl (Some true)). Qed.
