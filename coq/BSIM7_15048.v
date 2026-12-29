(* BSIM7_15048.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15048) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23994269816981 ops=22945459 p=12 *)
Lemma bsim_15048_00 : halts (TM_from_str "1RB1RA_1RC0RE_1LD1LC_0RA0LC_0RF1RD_1RG1RD_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22945475). vm_cast_no_check (eq_refl (Some true)). Qed.
