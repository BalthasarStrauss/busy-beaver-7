(* BSIM7_1029.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1029) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=238687344627 ops=2128998 p=12 *)
Lemma bsim_1029_00 : halts (TM_from_str "1RB---_1LC1LB_1RE1LD_0LC0LD_0RF1RE_1LD1RG_1LE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2129014). vm_cast_no_check (eq_refl (Some true)). Qed.
