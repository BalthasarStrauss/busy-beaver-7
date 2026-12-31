(* BSIM7_16377.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16377) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6895319751097 ops=21556525 p=7 *)
Lemma bsim_16377_00 : halts (TM_from_str "1RB0RA_1LC0RA_---0LD_1LE0LG_1RB1LF_0LG1LB_0LE1RD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21556541). vm_cast_no_check (eq_refl (Some true)). Qed.
