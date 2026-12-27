(* BSIM7_2651.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2651) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70570299598622 ops=34695647 p=12 *)
Lemma bsim_2651_00 : halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LC_0RF1RA_0RA0RG_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34695663). vm_cast_no_check (eq_refl (Some true)). Qed.
