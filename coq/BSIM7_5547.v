(* BSIM7_5547.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5547) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15948025046409 ops=23107578 p=7 *)
Lemma bsim_5547_00 : halts (TM_from_str "1RB1RE_1LC0RG_0RF1LD_1RA0LD_---0LF_1RD1RA_0RB1RC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 23107594). vm_cast_no_check (eq_refl (Some true)). Qed.
