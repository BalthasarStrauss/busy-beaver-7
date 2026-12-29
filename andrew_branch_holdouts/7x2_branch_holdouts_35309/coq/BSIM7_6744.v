(* BSIM7_6744.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6744) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=938249788151470 ops=192173953 p=11 *)
Lemma bsim_6744_00 : halts (TM_from_str "1RB---_1RC0RF_1LD1LC_0LE0LC_1RA1RE_1RG1LA_0RE0RD") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 192173969). vm_cast_no_check (eq_refl (Some true)). Qed.
