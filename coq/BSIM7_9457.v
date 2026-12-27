(* BSIM7_9457.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9457) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91783425150 ops=42488410 p=12 *)
Lemma bsim_9457_00 : halts (TM_from_str "1RB0LD_0LC1LE_0RA1LC_1LE1LA_0RF1RG_1RD1RE_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42488426). vm_cast_no_check (eq_refl (Some true)). Qed.
