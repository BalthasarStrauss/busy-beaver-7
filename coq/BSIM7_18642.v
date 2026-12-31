(* BSIM7_18642.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18642) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31531440157969 ops=24134338 p=12 *)
Lemma bsim_18642_00 : halts (TM_from_str "1RB1RD_1RC0RE_1LA0LC_---1LC_1RF1LA_1LA1RG_0RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24134354). vm_cast_no_check (eq_refl (Some true)). Qed.
