(* BSIM7_15473.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15473) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61572726653805 ops=22086644 p=12 *)
Lemma bsim_15473_00 : halts (TM_from_str "1RB1RG_1RC0RA_1LC1RD_1RA1LE_0LF0LD_1RC0RE_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22086660). vm_cast_no_check (eq_refl (Some true)). Qed.
