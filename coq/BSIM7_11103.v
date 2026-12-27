(* BSIM7_11103.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11103) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102696556931 ops=32179180 p=8 *)
Lemma bsim_11103_00 : halts (TM_from_str "1RB1LD_0LC---_1RA1LC_1RC0RE_1LF0LE_1RG0RA_1RD0RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 32179196). vm_cast_no_check (eq_refl (Some true)). Qed.
