(* BSIM7_6751.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6751) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23305650910 ops=32103909 p=12 *)
Lemma bsim_6751_00 : halts (TM_from_str "1RB0LC_1RC0RG_1LD0LF_1RF1RE_0RA1LC_1LA1LD_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32103925). vm_cast_no_check (eq_refl (Some true)). Qed.
