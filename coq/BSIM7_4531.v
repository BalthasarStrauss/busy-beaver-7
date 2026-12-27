(* BSIM7_4531.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4531) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23806111532394 ops=22333624 p=12 *)
Lemma bsim_4531_00 : halts (TM_from_str "1RB0LD_1LC0LC_0LA0RA_1LE1LF_1RD1LB_---1RG_1RD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22333640). vm_cast_no_check (eq_refl (Some true)). Qed.
