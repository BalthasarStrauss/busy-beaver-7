(* BSIM7_13492.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13492) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23806096475292 ops=22333624 p=12 *)
Lemma bsim_13492_00 : halts (TM_from_str "1RB0LD_1LC0LC_0LA0RA_1LE1RG_1RF1LB_1RD0RF_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22333640). vm_cast_no_check (eq_refl (Some true)). Qed.
