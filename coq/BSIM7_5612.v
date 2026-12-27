(* BSIM7_5612.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5612) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95607068825666 ops=31509899 p=7 *)
Lemma bsim_5612_00 : halts (TM_from_str "1RB0LC_1RC1RD_0LD0LG_0RF1LE_1LA0RE_0LE0LE_0RB---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31509915). vm_cast_no_check (eq_refl (Some true)). Qed.
