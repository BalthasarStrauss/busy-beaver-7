(* BSIM7_1825.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1825) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1969930945386 ops=6031912 p=12 *)
Lemma bsim_1825_00 : halts (TM_from_str "1RB---_1RC0LG_1RD0LC_0LE0RE_1RF1LC_1LC1RG_0RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 6031928). vm_cast_no_check (eq_refl (Some true)). Qed.
