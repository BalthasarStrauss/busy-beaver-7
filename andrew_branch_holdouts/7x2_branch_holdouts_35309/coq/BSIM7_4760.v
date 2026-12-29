(* BSIM7_4760.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4760) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104519074520 ops=58399314 p=12 *)
Lemma bsim_4760_00 : halts (TM_from_str "1RB---_1LC1RF_1LG0LD_1LE1RD_1RD1LF_1LE0RB_1RA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 58399330). vm_cast_no_check (eq_refl (Some true)). Qed.
