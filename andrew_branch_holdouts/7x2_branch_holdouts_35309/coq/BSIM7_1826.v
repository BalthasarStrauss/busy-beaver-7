(* BSIM7_1826.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1826) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2954889691518 ops=6031912 p=12 *)
Lemma bsim_1826_00 : halts (TM_from_str "1RB---_1RC0LG_1RD0LC_0LE0RE_1RF1LC_1LC1RG_1LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 6031928). vm_cast_no_check (eq_refl (Some true)). Qed.
