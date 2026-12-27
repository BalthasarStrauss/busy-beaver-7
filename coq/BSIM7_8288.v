(* BSIM7_8288.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8288) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134841484014 ops=38966213 p=12 *)
Lemma bsim_8288_00 : halts (TM_from_str "1RB1RC_0LC0RE_0RA1LD_1LE0LA_1RF1LD_---1RG_1RD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38966229). vm_cast_no_check (eq_refl (Some true)). Qed.
