(* BSIM7_9995.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9995) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=169286532715342 ops=43740786 p=12 *)
Lemma bsim_9995_00 : halts (TM_from_str "1RB0RE_1LC0RB_1LE0LD_0RE1LG_1LF1RA_1RE---_0LD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740802). vm_cast_no_check (eq_refl (Some true)). Qed.
