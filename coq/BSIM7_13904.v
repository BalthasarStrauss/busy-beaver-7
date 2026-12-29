(* BSIM7_13904.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13904) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23994284503959 ops=22945459 p=12 *)
Lemma bsim_13904_00 : halts (TM_from_str "1RB1RA_1RC0RE_1LD1LC_0RA0LC_0RF1LE_1RG1RD_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22945475). vm_cast_no_check (eq_refl (Some true)). Qed.
