(* BSIM7_2522.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2522) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30923890364238 ops=20213886 p=12 *)
Lemma bsim_2522_00 : halts (TM_from_str "1RB0RE_1LC1RA_1LE0LD_1LC1LF_1RA0LC_1LG0LE_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20213902). vm_cast_no_check (eq_refl (Some true)). Qed.
