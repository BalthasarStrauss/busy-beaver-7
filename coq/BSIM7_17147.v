(* BSIM7_17147.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17147) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91507181284676 ops=23548466 p=9 *)
Lemma bsim_17147_00 : halts (TM_from_str "1RB0RA_0RC0LC_1LD0RE_0LE0LG_1LF0LC_1RA0LD_0RD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23548482). vm_cast_no_check (eq_refl (Some true)). Qed.
