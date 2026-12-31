(* BSIM7_17811.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17811) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4414617499554 ops=22635976 p=12 *)
Lemma bsim_17811_00 : halts (TM_from_str "1RB1RA_1RC0LD_0RD0RA_0LE0LC_1LF---_1LB1LG_0LC1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22635992). vm_cast_no_check (eq_refl (Some true)). Qed.
