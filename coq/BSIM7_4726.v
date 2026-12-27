(* BSIM7_4726.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4726) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=94029390004525 ops=33941825 p=7 *)
Lemma bsim_4726_00 : halts (TM_from_str "1RB0RE_0RC---_0LD1RB_1LE1LG_1RA0LF_1RG0LC_1RC0LE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 33941841). vm_cast_no_check (eq_refl (Some true)). Qed.
