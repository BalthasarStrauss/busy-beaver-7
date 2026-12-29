(* BSIM7_15463.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15463) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69273602427870 ops=21084082 p=12 *)
Lemma bsim_15463_00 : halts (TM_from_str "1RB1LG_1LC1RB_1LE0RD_0RB1RD_---0LF_1LA0LD_1RF1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21084098). vm_cast_no_check (eq_refl (Some true)). Qed.
