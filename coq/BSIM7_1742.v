(* BSIM7_1742.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1742) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12125661789729 ops=25720437 p=12 *)
Lemma bsim_1742_00 : halts (TM_from_str "1RB---_1RC0LG_0RD1RD_1LE0RA_1RF1RD_1RE1LB_0LF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25720453). vm_cast_no_check (eq_refl (Some true)). Qed.
