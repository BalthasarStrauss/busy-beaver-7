(* BSIM7_2477.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2477) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40567194009223 ops=34127499 p=12 *)
Lemma bsim_2477_00 : halts (TM_from_str "1RB1LC_1LC0RE_0RA0LD_1RA1LF_1RA1RF_0LC1RG_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34127515). vm_cast_no_check (eq_refl (Some true)). Qed.
