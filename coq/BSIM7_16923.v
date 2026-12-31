(* BSIM7_16923.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16923) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13712441962610 ops=22769948 p=9 *)
Lemma bsim_16923_00 : halts (TM_from_str "1RB0LD_1LC0RG_0LE0RD_1RD0RB_1LF0LE_1LA---_0RA0RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22769964). vm_cast_no_check (eq_refl (Some true)). Qed.
